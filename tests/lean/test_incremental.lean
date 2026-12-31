import test_analysis

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Incremental
open CDCLSource SearchChain Propagation Translation Reachable Chain Analysis alloc.vec

-- The active trajectory covers every nonzero slot, not only the
-- forward implication from a log entry to its assignment.
def CompleteSlots {A : Type} (s : sat.Search A) (values : _root_.Array Entry) :=
  Trail s ∧ s.values.val.length = values.size ∧
  s.cause.val.length = values.size ∧ s.level.val.length = values.size ∧
  ∀ (i : Nat) (l : I32), s.values.val[i]? = some l →
    (∃ e, values[i]? = some e ∧ e.lit = l.val) ∧
    (l ≠ 0#i32 → i ∈ s.log.val.map UScalar.val)

def Stable {A : Type} (s : sat.Search A) (base db : _root_.Array Clause)
    (trail : List Entry) (values : _root_.Array Entry) :=
  representsSearch base db s trail values ∧ CompleteSlots s values ∧ s.depth.val = layer trail

theorem free_room {A : Type} (s : sat.Search A) (h : Trail s) (x : Usize)
    (free : s.values.val[x.val]? = some 0#i32) : s.log.val.length < Usize.max := by
  have fresh : x ∉ s.log.val := by
    intro hx
    obtain ⟨_,actual,nz⟩ := h.2.2 x hx
    exact nz (Option.some.inj (actual.symm.trans free))
  have distinct : (x :: s.log.val).Nodup := List.nodup_cons.mpr ⟨fresh,h.2.1⟩
  have unique := distinct.map (f := fun y => y.val) (fun _ _ eq => UScalar.eq_of_val_eq eq)
  have sub : (x :: s.log.val).map UScalar.val ⊆ List.range s.values.val.length := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hv with rfl|mem
    · exact (List.getElem?_eq_some_iff.mp free).choose
    · obtain ⟨l,read,_⟩ := h.2.2 _ mem
      exact (List.getElem?_eq_some_iff.mp read).choose
  have fits := unique.length_le_of_subset sub
  simp only [List.length_map,List.length_cons,List.length_range] at fits
  exact Nat.lt_of_lt_of_le fits s.values.property

theorem complete_write {A : Type} {s t : sat.Search A} {values : _root_.Array Entry}
    (h : CompleteSlots s values) (l : I32) (e : Entry)
    (eq : e.lit = l.val) (nz : l ≠ 0#i32)
    (free : s.values.val[(variableOf l).val]? = some 0#i32)
    (log : t.log.val = s.log.val ++ [variableOf l])
    (vs : t.values.val = s.values.val.set (variableOf l).val l)
    (cs : t.cause.val.length = s.cause.val.length)
    (ls : t.level.val.length = s.level.val.length)
    (same : t.consumed = s.consumed) : CompleteSlots t (Reachable.record values e) := by
  obtain ⟨trail,len,cause,level,slots⟩ := h
  have place : e.lit.natAbs = (variableOf l).val := by rw [eq,key_val]
  have inTable := (List.getElem?_eq_some_iff.mp free).choose
  have bound : (variableOf l).val < values.size := by omega
  have size : (Reachable.record values e).size = values.size := by simp [Reachable.record]
  refine ⟨(extend_trail s t trail _ _ nz free log vs same).1,?_,?_,?_,?_⟩
  · rw [vs,List.length_set,size,len]
  · rw [cs,cause,size]
  · rw [ls,level,size]
  intro i v read
  rw [vs] at read
  simp only [Reachable.record,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,place,log]
  by_cases hit : (variableOf l).val = i
  · subst i
    rw [List.getElem?_set_self inTable] at read
    cases read
    exact ⟨⟨e,by simp [bound],eq⟩,fun _ => by simp⟩
  · rw [List.getElem?_set_ne hit] at read
    obtain ⟨old,seen⟩ := slots i v read
    rw [ite_eq_right hit]
    exact ⟨old, fun ok => by simp [seen ok]⟩

-- A physical unit is described solely by the live row and assigned
-- signed words. The certificate is not an input to this predicate.
def unitAt {A : Type} (s : sat.Search A) (id : Usize) (l : I32) :=
  ∃ row, rowAt s.db id row ∧ l ∈ row ∧
    ∀ a ∈ row, a ≠ l → a ≠ 0#i32 ∧
      ∃ v : I32, s.values.val[(variableOf a).val]? = some v ∧ v.val = -a.val

theorem unique_row {db : sat.Rows I32} {id : Usize} {a b : List I32}
    (ha : rowAt db id a) (hb : rowAt db id b) : a = b := by
  obtain ⟨lo,hi,l,h,_,_,rfl⟩ := ha
  obtain ⟨lo',hi',l',h',_,_,rfl⟩ := hb
  rw [Option.some.inj (l.symm.trans l'),Option.some.inj (h.symm.trans h')]

theorem unit_checked {A : Type} (s : sat.Search A) (base db : _root_.Array Clause)
    (trail : List Entry) (values : _root_.Array Entry) (h : Stable s base db trail values)
    (l : I32) (id : Usize) (nz : l ≠ 0#i32)
    (free : s.values.val[(variableOf l).val]? = some 0#i32)
    (unit : unitAt s id l) :
    checkPush db values (layer trail) ⟨l.val,s.depth.val,id.val+1,trail.length⟩ = true := by
  obtain ⟨⟨⟨len,rows⟩,_,_⟩,⟨_,_,_,_,slots⟩,depth⟩ := h
  obtain ⟨row,atRow,mem,all⟩ := unit
  have size : id.val < db.size := by
    obtain ⟨_,_,_,upper,_,_,_⟩ := atRow
    have := (List.getElem?_eq_some_iff.mp upper).choose
    omega
  have hit := getElem?_pos db id.val size
  obtain ⟨ls,atOther,permutation⟩ := rows id _ hit
  have same := unique_row atOther atRow
  rw [same] at permutation
  obtain ⟨e,place,empty⟩ := (slots _ _ free).1
  rw [key_val] at place
  have nonzero : l.val ≠ 0 := fun hl => nz (IScalar.eq_of_val_eq hl)
  have member : l.val ∈ db[id.val] :=
    permutation.mem_iff.mp (List.mem_map.mpr ⟨l,mem,rfl⟩)
  have other : ∀ x ∈ db[id.val], x = l.val ∨ falseIn values x = true := by
    intro x present
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (permutation.mem_iff.mpr present)
    by_cases eq : a = l
    · exact .inl (congrArg IScalar.val eq)
    obtain ⟨na,v,hv,off⟩ := all a ha eq
    obtain ⟨value,occ,signed⟩ := (slots _ _ hv).1
    rw [key_val] at occ
    have valid : a.val ≠ 0 := fun az => na (IScalar.eq_of_val_eq az)
    right
    simp [falseIn,valid,occ,signed,off]
  simp [checkPush,nonzero,place,empty,depth,hit,member]
  exact other

theorem force_preserves {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (base db : _root_.Array Clause) (trail : List Entry) (values : _root_.Array Entry)
    (h : Stable s base db trail values) (l : I32) (id : Usize)
    (nz : l ≠ 0#i32) (free : s.values.val[(variableOf l).val]? = some 0#i32)
    (unit : unitAt s id l) :
    sat.Search.record ops s l (some id) ⦃ t =>
      let e := Entry.mk l.val s.depth.val (id.val+1) trail.length
      Stable t base db (e :: trail) (Reachable.record values e) ⦄ := by
  have checked := unit_checked s base db trail values h l id nz free unit
  obtain ⟨valid,unused⟩ := List.getElem?_eq_some_iff.mp free
  have cap := h.2.1
  have len := cap.2.1
  have csize := cap.2.2.1
  have lsize := cap.2.2.2.1
  have c : (variableOf l).val < s.cause.val.length := by omega
  have d : (variableOf l).val < s.level.val.length := by omega
  have space := free_room s cap.1 _ free
  apply spec_mono (exposes _ _ (record_exact ops s l (some id) valid unused c d space))
  rintro t ⟨⟨log,added,eq⟩,actual⟩
  have next := record_refines ops s h.1 l (some id) nz valid unused c d space checked
  rw [actual,spec_ok] at next
  refine ⟨next,?_,by rw [eq]; rfl⟩
  rw [eq]
  apply complete_write cap l _ rfl nz free added
  · exact Vec.set_val_eq ..
  · simp
  · simp
  · rfl

-- Every entry visited by the production rollback loop is in range.
theorem rollback_ready {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    {values : _root_.Array Entry} (cap : CompleteSlots s values) (target : Usize) :
    sat.Search.rollback ops s target ⦃ out =>
      out.2 = { s with values := out.2.values, consumed := out.1, depth := target } ∧
      (out.2.values.val,out.1.val) =
        SearchChain.undo s.level.val s.log.val target s.values.val s.log.val.length ⦄ := by
  apply rollback_exact
  intro i hi
  rw [getElem!_pos s.log.val i hi]
  obtain ⟨l,hit,_⟩ := cap.1.2.2 _ (List.getElem_mem _)
  have val := (List.getElem?_eq_some_iff.mp hit).choose
  have vsize := cap.2.1
  have lsize := cap.2.2.2.1
  exact ⟨by omega,val⟩

theorem empty_stable {A : Type} (s : sat.Search A)
    (db : _root_.Array Clause) (rows : aligned s.db db)
    (n : Nat) (vs : s.values.val = List.replicate n 0#i32)
    (cs : s.cause.val.length = n) (ls : s.level.val.length = n)
    (log : s.log.val = []) (zero : s.depth.val = 0) (start : s.consumed.val = 0) :
    Stable s db db [] (_root_.Array.replicate n default) := by
  have trail : Trail s := by simp [Trail,log,start]
  refine ⟨⟨rows,⟨by simp [log],by simp⟩,.start n⟩,⟨trail,?_,?_,?_,?_⟩,zero⟩
  · simp [vs]
  · simp [cs]
  · simp [ls]
  · intro i l hit
    simp [vs,List.getElem?_replicate] at hit
    obtain ⟨valid,rfl⟩ := hit
    exact ⟨⟨default,by simp [valid],rfl⟩,fun ne => False.elim (ne rfl)⟩

theorem depth_fits {A : Type} (s : sat.Search A) (base db : _root_.Array Clause)
    (trail : List Entry) (values : _root_.Array Entry) (h : Stable s base db trail values) :
    s.depth.val ≤ s.log.val.length := by
  have depth := prefix_depth (stack_prefix (all_prefixes h.1.2.2).2)
  have shorter (xs : List Entry) : (choices xs).length ≤ xs.length := by
    induction xs with
    | nil => exact le_rfl
    | cons e rest ih =>
      rw [choices]
      split <;> simp <;> omega
  have len := h.1.2.1.1
  rw [List.length_reverse] at len
  rw [h.2.2,depth,← len]
  exact shorter _

-- The decision arm increments depth before calling the same writer.
-- The pre-state has already drained its queue.
def choose {A : Type} (ops : sat.Activity A) (s : sat.Search A) (l : I32) := do
  let next ← s.depth + 1#usize
  sat.Search.record ops {s with depth := next} l none

theorem decision_preserves {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (base db : _root_.Array Clause) (trail : List Entry) (values : _root_.Array Entry)
    (h : Stable s base db trail values) (l : I32) (nz : l ≠ 0#i32)
    (free : s.values.val[(variableOf l).val]? = some 0#i32)
    (empty : s.consumed.val = s.log.val.length) :
    choose ops s l ⦃ t =>
      let e := Entry.mk l.val (layer trail + 1) 0 trail.length
      Stable t base db (e :: trail) (Reachable.record values e) ∧
      t.consumed.val+1 = t.log.val.length ⦄ := by
  have cap := h.2.1
  have space := free_room s cap.1 _ free
  have limit := depth_fits s base db trail values h
  unfold choose
  apply spec_bind (UScalar.add_spec (x := s.depth) (y := 1#usize) (by scalar_tac))
  intro j inc
  have dj : j.val = layer trail + 1 := by rw [← h.2.2]; simpa using inc
  let u := {s with depth := j}
  have before : representsSearch base db u trail values := h.1
  have safe : CompleteSlots u values := cap
  obtain ⟨valid,unused⟩ := List.getElem?_eq_some_iff.mp free
  have len := cap.2.1
  have csize := cap.2.2.1
  have lsize := cap.2.2.2.1
  have c : (variableOf l).val < s.cause.val.length := by omega
  have d : (variableOf l).val < s.level.val.length := by omega
  obtain ⟨old,slot,zero⟩ := (cap.2.2.2.2 _ _ free).1
  rw [key_val] at slot
  have nonzero : l.val ≠ 0 := fun eq => nz (IScalar.eq_of_val_eq eq)
  have checked : checkPush db values (layer trail)
      ⟨l.val,j.val,0,trail.length⟩ = true := by simp [checkPush,slot,zero,nonzero,dj]
  apply spec_mono (exposes _ _ (record_exact ops u l none valid unused c d space))
  rintro t ⟨⟨log,added,eq⟩,actual⟩
  have next := record_refines ops u before l none nz valid unused c d space checked
  rw [actual,spec_ok] at next
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [← dj]; exact next
  · rw [eq]
    apply complete_write safe l _ rfl nz free added
    · exact Vec.set_val_eq ..
    · simp
    · simp
    · rfl
  · rw [eq]; exact dj
  · rw [eq]
    change s.consumed.val+1 = log.val.length
    rw [added,List.length_append,empty]
    rfl

-- These routines are only for the finite, independently checked transcript.
-- A model lists signed literals in increasing variable order.
abbrev Table := List (List Int)

def modelOf (n bits : Nat) : List Int :=
  (List.range n).map fun i =>
    let l := Int.ofNat (i+1)
    if bits.testBit i then l else -l

def matchesFormula (rows : Table) (model : List Int) :=
  rows.all fun c => c.any model.contains

def denseWord (map : List Int) (row : List Int) :=
  row.map fun (l : Int) => if l < 0 then -map[l.natAbs]! else map[l.natAbs]!

def validAnswer (models : Table) (units : List Int) (endCode : Nat)
    (model : List Int) (answer : Int) : Bool :=
  let feasible := models.any fun m => units.all m.contains
  if endCode == 1 then answer == 1 && models.contains model && units.all model.contains
  else answer == 0 && model.isEmpty && !feasible &&
    (endCode == 3 || (endCode == 2 && models.isEmpty))

theorem answer_sound {models : Table} {units model : List Int} {code : Nat} {answer : Int}
    (pass : validAnswer models units code model answer = true) :
    (answer = 1 ∧ code = 1 ∧ model ∈ models ∧ ∀ x ∈ units, x ∈ model) ∨
    (answer = 0 ∧ (code = 2 ∨ code = 3) ∧
      ¬∃ m ∈ models, ∀ x ∈ units, x ∈ m) := by
  unfold validAnswer at pass
  split at pass
  · simp at pass
    left
    grind
  · right
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at pass
    refine ⟨pass.1.1.1,by tauto,?_⟩
    rintro ⟨m,mem,yes⟩
    have found : (models.any fun m => units.all m.contains) = true :=
      List.any_eq_true.mpr ⟨m,mem,by simpa using yes⟩
    have no := pass.1.2
    rw [found] at no
    contradiction

def keptPrefix (trail : List Entry) (units : List Int) : Nat := Id.run do
  let mut k := 0
  for l in units do
    let some e := trail.find? (fun v => v.lit == l) | break
    if e.level > k then
      if e.reason != 0 || e.level != k+1 then break
      k := e.level
  return k

def numeric (args : List String) : IO (List Int) := do
  let some ns := args.mapM String.toInt? | throw (IO.userError "invalid query field")
  return ns

-- Recover the exact suffix verified by Chain.replayCert, including all
-- intervening edits. Do not re-expand the large stress prefix here.
def sessionSuffix (cert : String) : IO (List String) := do
  let mut rows : List String := []
  let mut starts := 0
  for line in ← IO.FS.lines cert do
    if line.startsWith "INIT " then starts := starts+1
    if starts > 3 then
      match line.splitOn " " with
      | ["RUN",a,b,c,d] =>
        let [x,lev,step,n] ← numeric [a,b,c,d] | throw (IO.userError "invalid run")
        for k in [:n.toNat] do
          rows := s!"PUSH {x+step*Int.ofNat k} {lev+Int.ofNat k} 0" :: rows
      | _ => rows := line :: rows
  unless starts == 99 do throw (IO.userError "wrong number of session starts")
  return rows.reverse

-- The original stimulus uses all eight pins and first-occurrence
-- numbering. The proof of answer_sound itself has no width parameter.
def verifySessions (root : String) : IO Unit := do
  let mut trace ← sessionSuffix (root ++ ".cert")
  let scores ← IO.FS.lines (root ++ ".scores")
  let mut replies := scores.toList.filter fun line =>
    line.startsWith "ANSWER " || line.startsWith "KEEP "
  let mut rs : Nat := 0
  let mut count := 64
  let mut phase := "idle"
  let mut rows : Table := []
  let mut remaining := 0
  let mut dense : List Int := []
  let mut models : Table := []
  let mut localRows : Table := []
  let mut requested : List Int := []
  let mut witness : List Int := []
  let mut trail : List Entry := []
  let mut jump : Option Nat := none
  let mut closed := false
  let mut invalidSeen := false
  let mut timeoutSeen := false
  let mut timed := false
  let mut endCode := 0
  let mut answers := 0
  let mut opens := 0
  let mut rejects := 0
  for line in ← IO.FS.lines (root ++ ".queries") do
    let tag :: fields := line.splitOn " " | throw (IO.userError "missing query event")
    let (kind,args) ← if tag == "CERT" || tag == "Q" then do
        let k :: xs := fields | throw (IO.userError "empty query event")
        pure (k,xs)
      else pure (tag,fields)
    -- Never dispatch a query payload as a heap transition.
    let origin := match tag with
      | "Q" => ["BEGIN","CLAUSE","MAP","INVALID","TIME","QUERY","DENSE","END",
                "DENSEMODEL","MODEL"].contains kind
      | "CERT" => ["INIT","INPUT","BASE","ROW","PUSH","REWIND","PICK","PRE","TOP",
                   "START","RESOLVE","ASSERT","BACK","REDUCE","LEARN","PUBLISHED"].contains kind
      | _ => ["ANSWER","KEEP","WATCH"].contains tag
    unless origin do throw (IO.userError "wrong event origin")
    if tag == "CERT" || tag == "WATCH" then
      let actual := if tag == "CERT" then String.intercalate " " fields else line
      unless trace.head? == some actual do throw (IO.userError "detached trail")
      trace := trace.tail
      if timed && phase == "run" && (kind != "REWIND" || jump.isNone) then
        throw (IO.userError "search after deadline")
    if tag == "ANSWER" || tag == "KEEP" then
      unless replies.head? == some line do throw (IO.userError "detached result")
      replies := replies.tail
    let ns ← numeric args
    match kind,ns with
    | "BEGIN", [r,n] =>
      unless phase == "idle" && r == Int.ofNat rs && count == 64 && n > 0 do
        throw (IO.userError "bad session start")
      rs := rs+1
      count := 0
      rows := []
      remaining := n.toNat
      invalidSeen := false
      timeoutSeen := false
      closed := false
      trail := []
      phase := "base"
    | "CLAUSE", _ =>
      unless phase == "base" && remaining > 0 && !ns.isEmpty &&
          ns.all (fun x => x != 0 && x.natAbs ≤ 8) do throw (IO.userError "bad source")
      remaining := remaining-1
      rows := ns :: rows
    | "MAP", _ =>
      unless phase == "base" && remaining == 0 do throw (IO.userError "bad projection order")
      rows := rows.reverse
      let pins := (List.range 8).map (·+1)
      let ids := ((rows.flatten.map Int.natAbs) ++ pins).eraseDups
      let expected := pins.map fun p => Int.ofNat (ids.idxOf p + 1)
      unless ns == 0 :: expected do throw (IO.userError "bad local numbering")
      dense := ns
      localRows := rows.map (denseWord dense)
      models := ((List.range 256).map (modelOf 8)).filter (matchesFormula rows)
      phase := "init"
    | "INIT", [9,n] =>
      unless phase == "init" && n == Int.ofNat rows.length do throw (IO.userError "bad init")
      phase := "inputs"
    | "INPUT", _ =>
      unless phase == "inputs" && localRows.head? == some ns do throw (IO.userError "bad projection")
      localRows := localRows.tail
    | "BASE", [_] =>
      unless phase == "inputs" && localRows.isEmpty do throw (IO.userError "wrong base")
      phase := "idle"
    | "ROW", _ =>
      unless phase == "idle" && count == 0 do throw (IO.userError "unexpected row")
    | "INVALID", [9] =>
      unless phase == "idle" && count == 0 && !invalidSeen do throw (IO.userError "unexpected invalid pin")
      invalidSeen := true
    | "TIME", [r] =>
      unless phase == "idle" && !closed && r+1 == Int.ofNat rs && !timeoutSeen &&
          (count == 32 || (count == 0 && !models.isEmpty && !invalidSeen)) do
        throw (IO.userError "unexpected timeout")
      timeoutSeen := true
      requested := []
      timed := true
      phase := "dense"
    | "QUERY", r :: q :: xs =>
      unless phase == "idle" && count < 64 && r+1 == Int.ofNat rs && q == Int.ofNat count &&
          xs.all (fun x => x != 0 && x.natAbs ≤ 8) do throw (IO.userError "query mismatch")
      let due := (count == 0 && !models.isEmpty) || (count == 32 && !closed)
      unless invalidSeen && timeoutSeen == due do throw (IO.userError "missing boundary test")
      timeoutSeen := false
      requested := xs
      timed := false
      phase := "dense"
    | "DENSE", _ =>
      unless phase == "dense" && ns == denseWord dense requested do throw (IO.userError "bad pins")
      phase := if closed then "run" else "keep"
    | "KEEP", [k] =>
      let level := keptPrefix trail (denseWord dense requested)
      unless phase == "keep" && k == Int.ofNat level do throw (IO.userError "wrong retained level")
      jump := if layer trail > level then some level else none
      phase := "run"
    | "PUSH", [l,d,r] =>
      unless phase == "run" && jump.isNone && !closed do throw (IO.userError "push outside query")
      trail := ⟨l,d.toNat,r.toNat,trail.length⟩ :: trail
    | "REWIND", [d,n] =>
      unless phase == "run" && !closed && jump.all (· == d.toNat) && n.toNat ≤ trail.length do
        throw (IO.userError "incorrect rewind")
      trail := trail.drop (trail.length-n.toNat)
      jump := none
    | "END", [e] =>
      unless phase == "run" && jump.isNone && (!closed || e == 2) && e ≥ 1 && e ≤ 4 do
        throw (IO.userError "invalid end")
      if e == 2 then
        unless models.isEmpty do throw (IO.userError "invalid root refutation")
        closed := true
      if timed then
        unless e == 4 do throw (IO.userError "timeout converted to verdict")
        opens := opens+1
        phase := "idle"
      else
        if e == 3 then
          let mismatched := (denseWord dense requested).find? fun l =>
            !trail.any (fun a => a.lit == l)
          let some mismatch := mismatched | throw (IO.userError "no opposite assumption")
          unless trail.any (fun a => a.lit == -mismatch) do
            throw (IO.userError "assumption was free")
          rejects := rejects+1
        endCode := e.toNat
        witness := []
        phase := if e == 1 then "denseModel" else "answer"
    | "DENSEMODEL", _ =>
      unless phase == "denseModel" && ns.map Int.natAbs == (List.range 8).map (·+1) &&
          trail.all (fun e => ns.contains e.lit) do throw (IO.userError "model disagrees with trail")
      witness := ns
      phase := "model"
    | "MODEL", _ =>
      unless phase == "model" && models.contains ns &&
          (denseWord dense ns).all witness.contains do throw (IO.userError "model does not expand")
      witness := ns
      phase := "answer"
    | "ANSWER", [r,q,a] =>
      unless phase == "answer" && r+1 == Int.ofNat rs && q == Int.ofNat count &&
          validAnswer models requested endCode witness a do throw (IO.userError "unjustified answer")
      count := count+1
      answers := answers+1
      phase := "idle"
    | _, _ =>
      unless phase == "run" && jump.isNone && !closed && (tag == "CERT" || tag == "WATCH") do
        throw (IO.userError "extra event")
  unless rs == 96 && count == 64 && phase == "idle" && answers == 6144 &&
      trace.isEmpty && replies.isEmpty && opens > 0 && rejects > 0 do
    throw (IO.userError "incomplete session replay")
  IO.println s!"> INFO: [sessions] {root} sessions={rs} answers={answers} timeouts={opens} rejected={rejects}"

-- Structured preprocessor fragments. A branch chain is a conditional
-- with the remaining alternatives in its false arm. The guards are
-- resolved macro-presence tests, not unevaluated source strings.
inductive Block where
  | word (token : String)
  | seq (left right : Block)
  | branch (hit : Bool) (yes no : Block)

inductive Directive where
  | emit (token : String)
  | enter (hit : Bool)
  | otherwise
  | leave

def flatten : Block → List Directive
  | .word token => [.emit token]
  | .seq a b => flatten a ++ flatten b
  | .branch hit a b =>
      [.enter hit] ++ flatten a ++ [.otherwise] ++ flatten b ++ [.leave]

def meaning : Block → List String
  | .word token => [token]
  | .seq a b => meaning a ++ meaning b
  | .branch hit a b => if hit then meaning a else meaning b

abbrev Frames := List (Bool × Bool × Bool)

def interpret (live : Bool) (stack : Frames) : List Directive → Result (Option (List String))
  | [] => ok (if stack.isEmpty then some [] else none)
  | .emit word :: rest => do
    let tail ← interpret live stack rest
    ok (if live then tail.map (word :: ·) else tail)
  | .enter matchBit :: rest => do
    let choice ← rtl.select_arm live false matchBit
    interpret choice.1 ((live,choice.2,false) :: stack) rest
  | .otherwise :: rest =>
    match stack with
    | (parent,taken,false) :: after => do
      let choice ← rtl.select_arm parent taken true
      interpret choice.1 ((parent,choice.2,true) :: after) rest
    | _ => ok none
  | .leave :: rest =>
    match stack with
    | (parent,_,_) :: after => interpret parent after rest
    | [] => ok none

theorem select_result (live taken test : Bool) :
    rtl.select_arm live taken test =
      ok (live && !taken && test,taken || test) := by
  cases live <;> cases taken <;> cases test <;> simp [rtl.select_arm]

theorem balanced (b : Block) (live : Bool) (stack : Frames) (rest : List Directive)
    (suffix : Option (List String)) (after : interpret live stack rest = ok suffix) :
    interpret live stack (flatten b ++ rest) =
      ok (suffix.map fun tail => (if live then meaning b else []) ++ tail) := by
  induction b generalizing live stack rest suffix with
  | word s =>
    simp only [flatten,List.singleton_append,interpret,after,bind_ok,meaning]
    cases live <;> cases suffix <;> rfl
  | seq a b left right =>
    rw [flatten,List.append_assoc, left live stack _ _ (right live stack rest suffix after)]
    cases live <;> cases suffix <;> simp [meaning]
  | branch hit a b left right =>
    simp only [flatten,List.append_assoc,List.cons_append,List.nil_append]
    have close : interpret (live && !hit && true) ((live,true,true)::stack)
        (.leave::rest) = ok suffix := by rw [interpret]; exact after
    have tail := right _ _ _ _ close
    have middle : interpret (live && !false && hit) ((live,false || hit,false)::stack)
        (.otherwise :: (flatten b ++ .leave :: rest)) =
        ok (suffix.map fun t => (if live && !hit && true then meaning b else []) ++ t) := by
      simp only [interpret,select_result,bind_ok,Bool.false_or,Bool.or_true]
      exact tail
    have front := left _ _ _ _ middle
    rw [interpret,select_result,bind_ok]
    rw [front]
    cases live <;> cases hit <;> cases suffix <;> simp [meaning]

theorem preprocessor (b : Block) : interpret true [] (flatten b) = ok (some (meaning b)) := by
  simpa using balanced b true [] [] (some []) (by simp [interpret])

#print axioms free_room
#print axioms complete_write
#print axioms unique_row
#print axioms unit_checked
#print axioms force_preserves
#print axioms rollback_ready
#print axioms empty_stable
#print axioms depth_fits
#print axioms decision_preserves
#print axioms answer_sound
#print axioms select_result
#print axioms balanced
#print axioms preprocessor

#eval verifySessions "../ordered/rust"
#eval verifySessions "../ordered/rattle"

end Incremental
