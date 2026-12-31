import test_cdcl_chain

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Reachable
open Chain SearchChain Propagation Translation alloc.vec

structure Cut (A : Type) where
  scores : List A
  seen : List Bool
  tail : List I32
  num : Nat

def view {A : Type} (scores : Vec A) (marks : Vec Bool) (tail : Vec I32) (n : Usize) :
    Cut A := ⟨scores.val,marks.val,tail.val,n.val⟩

-- A pure signed-clause fold. Values are deliberately not evaluated in a
-- commutative semiring: the order of floating-point updates matters.
def addLit {A : Type} (add : A → A → A) (bump : A) (levels : List Usize)
    (depth pivot : Usize) (st : Cut A) (lit : I32) : Cut A :=
  let x := variableOf lit
  let level := levels[x.val]!
  let mark := decide (x ≠ pivot ∧ level ≠ 0#usize ∧ st.seen[x.val]! = false)
  { scores := if mark then st.scores.set x.val (add (st.scores[x.val]?.getD bump) bump)
              else st.scores
    seen := if mark then st.seen.set x.val true else st.seen
    tail := if mark && level != depth then st.tail ++ [lit] else st.tail
    num := st.num + if mark && level == depth then 1 else 0 }

theorem reason_step {A : Type} (add : A → A → A) (grow shrink : A → A)
    (large : A → Bool) (levels : Vec Usize) (depth pivot : Usize)
    (bump : A) (r : Slice I32) (scores : Vec A) (seen : Vec Bool)
    (tail : Vec I32) (count i : Usize)
    (valid : i.val < r.val.length)
    (safe : let x := variableOf r.val[i.val]!
            x.val < levels.val.length ∧ x.val < seen.val.length ∧ x.val < scores.val.length)
    (countRoom : count.val < Usize.max) (tailRoom : tail.val.length < Usize.max) :
    sat.Search.add_reason_loop.body (operations add grow shrink large)
      levels depth pivot bump r scores seen tail count i ⦃ result =>
        ∃ a b c n j, result = cont (a,b,c,n,j) ∧ j.val = i.val+1 ∧
          view a b c n = addLit add bump levels.val depth pivot (view scores seen tail count)
            r.val[i.val]! ⦄ := by
  have lt : i < r.len := valid
  simp only [sat.Search.add_reason_loop.body,ite_eq_left lt,Vec.index_slice_index,
    Vec.index_mut_slice_index,lift,bind_ok,Vec.deref_mut]
  apply spec_bind (Slice.index_usize_spec r i valid)
  intro l read
  have eq : r.val[i.val]! = l := by rw [getElem!_pos r.val _ valid,read]
  rw [eq] at safe ⊢
  simp only [unsigned_abs_correct,bind_ok]
  obtain ⟨vl,vm,va⟩ := safe
  let x := variableOf l
  apply spec_bind (Vec.index_usize_spec levels x vl)
  intro level hlevel
  have fetchLevel : levels.val[x.val]! = level := by rw [getElem!_pos levels.val _ vl,hlevel]
  apply spec_bind (visit_exact seen.slice tail count x pivot level depth l vm countRoom tailRoom)
  rintro ⟨mark,s,r',n⟩ post
  let e : Event := ⟨x,pivot,level,depth,l⟩
  rw [event_marker seen.slice e vm] at post
  obtain ⟨hf,hs,hr,hn⟩ := post
  change mark = eventMask seen.slice e at hf
  change s = markedAfter seen.slice e at hs
  have step : ∀ a : Vec A,
      a.val = (if mark then scores.val.set x.val (add (scores.val[x.val]?.getD bump) bump)
               else scores.val) →
      view a ⟨s⟩ r' n = addLit add bump levels.val depth pivot (view scores seen tail count) l := by
    intro a ha
    unfold view addLit
    change r'.val = (if mark && level != depth then tail.val ++ [l] else tail.val) at hr
    change n.val = count.val + (if mark && level == depth then 1 else 0) at hn
    have flag : decide (x ≠ pivot ∧ level ≠ 0#usize ∧ seen.val[x.val]! = false) = mark := hf.symm
    have marks : s.val = if mark then seen.val.set x.val true else seen.val := by
      rw [hs]
      unfold markedAfter
      rw [← hf]
      split
      · exact Slice.set_val_eq ..
      · rfl
    simp only [ha,hr,hn,show variableOf l = x from rfl,fetchLevel,flag]
    rw [show (⟨s⟩ : Vec Bool).val = _ from marks]
  apply spec_bind (Pₘ := fun p =>
    view p.1 p.2 r' n = addLit add bump levels.val depth pivot (view scores seen tail count) l)
  rotate_left
  · rintro ⟨a,b⟩ eqState
    apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    intro j hj
    apply (spec_ok ..).mpr
    exact ⟨a,b,r',n,j,rfl,by simpa using hj,eqState⟩
  cases mark
  · apply (spec_ok ..).mpr
    exact step scores (by simp)
  · simp only [ite_true,operations,bind_ok]
    apply spec_bind (Vec.index_usize_spec scores x va)
    intro score hscore
    apply spec_bind (Vec.index_mut_usize_spec scores x va)
    rintro ⟨_,put⟩ hp
    simp only [uncurry'_pair] at hp
    rw [hp.2]
    apply (spec_ok ..).mpr
    exact step _ (by simp [hscore,getElem?_pos scores.val x.val va])

theorem cut_sizes {A : Type} (add : A → A → A) (bump : A) (levels : List Usize)
    (depth pivot : Usize) (s : Cut A) (l : I32) :
    let t := addLit add bump levels depth pivot s l
    t.scores.length = s.scores.length ∧ t.seen.length = s.seen.length ∧
      t.tail.length ≤ s.tail.length + 1 ∧ t.num ≤ s.num + 1 := by
  simp only [addLit]
  refine ⟨?_,?_,?_,?_⟩ <;> split <;> simp

abbrev Work (A : Type) := Vec A × Vec Bool × Vec I32 × Usize × Usize

def ReasonBounds {A : Type} (levels : Vec Usize) (s : Cut A) (row : List I32) :=
  s.num + row.length ≤ Usize.max ∧ s.tail.length + row.length ≤ Usize.max ∧
  ∀ l ∈ row, (variableOf l).val < levels.val.length ∧
    (variableOf l).val < s.seen.length ∧ (variableOf l).val < s.scores.length

theorem reason_loop {A : Type} (add : A → A → A) (grow shrink : A → A)
    (large : A → Bool) (levels : Vec Usize) (depth pivot : Usize)
    (bump : A) (r : Slice I32) (scores : Vec A) (seen : Vec Bool)
    (tail : Vec I32) (count : Usize)
    (bounds : ReasonBounds levels (view scores seen tail count) r.val) :
    sat.Search.add_reason_loop (operations add grow shrink large) levels scores depth seen
      pivot tail count bump r 0#usize ⦃ result =>
        view result.1 result.2.1 result.2.2.1 result.2.2.2 =
          r.val.foldl (addLit add bump levels.val depth pivot) (view scores seen tail count) ⦄ := by
  let f := addLit add bump levels.val depth pivot
  let init := view scores seen tail count
  let inv : Work A → Prop := fun (a,b,c,n,i) =>
    i.val ≤ r.val.length ∧ a.val.length = scores.val.length ∧ b.val.length = seen.val.length ∧
    c.val.length ≤ tail.val.length + i.val ∧ n.val ≤ count.val + i.val ∧
    view a b c n = (r.val.take i.val).foldl f init
  obtain ⟨cn,tn,safe⟩ := bounds
  simp only [view] at cn tn safe
  unfold sat.Search.add_reason_loop
  apply loop.spec_decr_nat (fun p => r.val.length - p.2.2.2.2.val) inv
  · rintro ⟨a,b,c,n,i⟩ h
    obtain ⟨le,al,bl,cl,nl,prev⟩ := h
    by_cases inside : i.val < r.val.length
    · have valid := safe r.val[i.val]! (by
        rw [getElem!_pos r.val _ inside]; exact List.getElem_mem _)
      rw [← al,← bl] at valid
      apply spec_mono (reason_step add grow shrink large levels depth pivot bump r
        a b c n i inside valid (by omega) (by omega))
      intro out post
      obtain ⟨x,y,z,m,j,rfl,hj,eq⟩ := post
      have sizes := cut_sizes add bump levels.val depth pivot (view a b c n) r.val[i.val]!
      rw [← eq] at sizes
      simp only [view] at sizes
      refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
      · exact show j.val ≤ r.val.length by omega
      · exact sizes.1.trans al
      · exact sizes.2.1.trans bl
      · exact show z.val.length ≤ tail.val.length + j.val by omega
      · exact show m.val ≤ count.val + j.val by omega
      · rw [eq,hj,← List.take_append_getElem inside,List.foldl_append,
          List.foldl_cons,List.foldl_nil,← prev,getElem!_pos r.val _ inside]
      · exact show r.val.length - j.val < r.val.length - i.val by omega
    · have atEnd : i.val = r.val.length := by omega
      have stop : ¬i < r.len := inside
      simp only [sat.Search.add_reason_loop.body,ite_eq_right stop,spec_ok]
      rw [atEnd,List.take_length] at prev
      exact prev
  · simp [inv,init]

theorem reason_exact {A : Type} (add : A → A → A) (grow shrink : A → A)
    (large : A → Bool) (s : sat.Search A) (id pivot : Usize)
    (bump : A) (tail : Vec I32) (count : Usize) (lo hi : Usize)
    (low : s.db.offsets.val[id.val]? = some lo)
    (high : s.db.offsets.val[id.val+1]? = some hi)
    (ordered : lo.val ≤ hi.val) (fits : hi.val ≤ s.db.data.val.length)
    (bounds : ReasonBounds s.level (view s.activity s.seen tail count)
      (s.db.data.val.slice lo.val hi.val)) :
    sat.Search.add_reason (operations add grow shrink large) s id pivot tail count bump ⦃ out =>
      out.1 = { s with activity := out.1.activity, seen := out.1.seen } ∧
      view out.1.activity out.1.seen out.2.1 out.2.2 =
        (s.db.data.val.slice lo.val hi.val).foldl (addLit add bump s.level.val s.depth pivot)
          (view s.activity s.seen tail count) ⦄ := by
  obtain ⟨l,hl⟩ := List.getElem?_eq_some_iff.mp low
  obtain ⟨h,hh⟩ := List.getElem?_eq_some_iff.mp high
  simp only [sat.Search.add_reason, sat.Rows.Insts.CoreOpsIndexIndexUsizeSlice.index,
    Vec.index_slice_index,Std.bind_assoc]
  apply spec_bind (Vec.index_usize_spec s.db.offsets id l)
  intro a ha
  rw [hl] at ha
  subst a
  apply spec_bind (UScalar.add_spec (x := id) (y := 1#usize) (by scalar_tac))
  intro j hj
  have succ : j.val = id.val+1 := by simpa using hj
  apply spec_bind (Vec.index_usize_spec s.db.offsets j (by scalar_tac))
  intro b hb
  have val : b = hi := by rw [hb]; simpa only [succ] using hh
  clear hb
  subst b
  apply spec_bind (Vec.index_Range_spec s.db.data ⟨lo,hi⟩ ordered fits)
  intro r hr
  have slice : r.val = s.db.data.val.slice lo.val hi.val := hr.1
  rw [← slice] at bounds
  apply spec_bind (reason_loop add grow shrink large s.level s.depth pivot bump
    r s.activity s.seen tail count bounds)
  rintro ⟨a,b,c,n⟩ exactCut
  apply (spec_ok ..).mpr
  rw [slice] at exactCut
  exact ⟨rfl,exactCut⟩


-- A single iteration of the actual analysis loop, including the test that
-- stops before reading the decision variable's (absent) cause.
theorem production_pick {A : Type} (add : A → A → A) (grow shrink : A → A)
    (large : A → Bool) (s : sat.Search A) (id pivot : Usize)
    (bump : A) (tail : Vec I32) (count cursor : Usize) (lo hi : Usize) (base : Nat)
    (low : s.db.offsets.val[id.val]? = some lo)
    (high : s.db.offsets.val[id.val+1]? = some hi)
    (ordered : lo.val ≤ hi.val) (fits : hi.val ≤ s.db.data.val.length)
    (bounds : ReasonBounds s.level (view s.activity s.seen tail count)
      (s.db.data.val.slice lo.val hi.val))
    (limit : cursor.val ≤ s.log.val.length)
    (cut : Cut A)
    (spec : cut = (s.db.data.val.slice lo.val hi.val).foldl
      (addLit add bump s.level.val s.depth pivot) (view s.activity s.seen tail count))
    (valid : ∀ i, i < cursor.val → s.log.val[i]!.val < cut.seen.length)
    (front : List Nat)
    (frontier : (List.range cursor.val).filter
      (fun j => decide (base ≤ j) && cut.seen[s.log.val[j]!.val]!) = front)
    (tracks : cut.num = front.length) (pos : 0 < cut.num)
    (causes : ∀ i, base < i → i < cursor.val →
      ∃ src, s.cause.val[s.log.val[i]!.val]? = some (some src)) :
    sat.Search.analyze_loop0.body (operations add grow shrink large) bump
      s.learned s.phases s.db s.binary s.watches s.values s.cause s.level s.order
      s.activity s.log s.consumed s.depth s.seen tail id count cursor pivot ⦃ r =>
      ∃ i : Usize, i.val ∈ front ∧ (∀ j ∈ front, j ≤ i.val) ∧
        let p := s.log.val[i.val]!
        match r with
        | done (u,v,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks,row,x) =>
          front = [i.val] ∧ x = p ∧ row.val = cut.tail ∧ scores.val = cut.scores ∧
          marks.val = cut.seen.set p.val false ∧
          (u,v,db,bin,w,vals,causes,levels,order,log,ptr,depth) =
          (s.learned,s.phases,s.db,s.binary,s.watches,s.values,s.cause,s.level,s.order,
            s.log,s.consumed,s.depth)
        | cont (u,v,db,bin,w,vals,causes,levels,order,scores,log,ptr,depth,marks,row,src,left,next,x) =>
          1 < cut.num ∧ x = p ∧ next = i ∧ left.val+1 = cut.num ∧
          s.cause.val[p.val]? = some (some src) ∧ row.val = cut.tail ∧
          scores.val = cut.scores ∧ marks.val = cut.seen.set p.val false ∧
          (u,v,db,bin,w,vals,causes,levels,order,log,ptr,depth) =
          (s.learned,s.phases,s.db,s.binary,s.watches,s.values,s.cause,s.level,s.order,
            s.log,s.consumed,s.depth) ⦄ := by
  unfold sat.Search.analyze_loop0.body
  apply spec_bind (reason_exact add grow shrink large s id pivot bump tail count
    lo hi low high ordered fits bounds)
  rintro ⟨t,row,n⟩ ⟨state,out⟩
  change t = { s with activity := t.activity, seen := t.seen } at state
  have fixed := congrArg (fun u : sat.Search A =>
    (u.learned,u.phases,u.db,u.binary,u.watches,u.values,u.cause,u.level,u.order,
      u.log,u.consumed,u.depth)) state
  rw [← spec] at out
  have mark : t.seen.val = cut.seen := congrArg Cut.seen out
  have score : t.activity.val = cut.scores := congrArg Cut.scores out
  have words : row.val = cut.tail := congrArg Cut.tail out
  have cnt : n.val = cut.num := congrArg Cut.num out
  have flag : t.seen.slice.val = cut.seen := mark
  have same : live s.log.slice t.seen.slice base cursor.val = front := by
    unfold live
    rw [flag]
    exact frontier
  have unroll : s.log.deref = s.log.slice := by apply Slice.ext; simp [Vec.deref]; rfl
  have logEq : t.log = s.log := by rw [state]
  have causeEq : t.cause = s.cause := by rw [state]
  simp only [lift, Vec.deref_mut, bind_ok, Vec.index_slice_index]
  apply spec_bind (pop_latest t.log.deref t.seen.slice cursor n base
    (by rw [logEq,unroll]; exact limit)
    (by rw [flag,logEq,unroll]; exact valid)
    (by rw [logEq,unroll,same,cnt,tracks])
    (by omega))
  rintro ⟨⟨i,x,left⟩,seen⟩ chosen
  dsimp only at chosen
  rw [logEq,unroll,same] at chosen
  obtain ⟨mem,eq,reset,step,last,stop⟩ := chosen
  change x = s.log.val[i.val]! at eq
  have cleared : seen.val = cut.seen.set x.val false := by rw [reset,← flag]; simp [Slice.set,Slice.setAtNat]
  change (if left = 0#usize then _ else _) ⦃ _ ⦄
  split
  next zero =>
    have h : left.val = 0 := by rw [zero]; rfl
    apply (spec_ok ..).mpr
    exact ⟨i,mem,last,stop.mp h,eq,words,score,by rw [← eq]; exact cleared,fixed⟩
  next nonzero =>
    have nz : left.val ≠ 0 := fun h => nonzero (UScalar.eq_of_val_eq h)
    have more : 1 < cut.num := by omega
    have after : base < i.val := by
      by_contra early
      have sub : front ⊆ [i.val] := by
        intro j hj
        have low := ((live_iff s.log.slice t.seen.slice base cursor.val j).mp (same.symm ▸ hj)).1
        have high := last j hj
        exact List.mem_singleton.mpr (by omega)
      have distinct : front.Nodup := by rw [← frontier]; exact List.nodup_range.filter _
      have small := List.Nodup.length_le_of_subset distinct sub
      simp at small
      omega
    have inRange := ((live_iff s.log.slice t.seen.slice base cursor.val i.val).mp
      (same.symm ▸ mem)).2.1
    obtain ⟨source,lookup⟩ := causes i.val after inRange
    have copy := lookup
    rw [← eq,← causeEq] at lookup
    obtain ⟨bound,read⟩ := List.getElem?_eq_some_iff.mp lookup
    apply spec_bind (Vec.index_usize_spec t.cause x bound)
    intro value val
    rw [val,read]
    simp only [core.option.Option.expect,ofOption,bind_ok]
    apply (spec_ok ..).mpr
    exact ⟨i,mem,last,more,eq,rfl,step.trans cnt,copy,words,score,by rw [← eq]; exact cleared,fixed⟩

-- The unchanged watcher may retain a stale blocker after its partner
-- moves. Its membership, rather than equality to either head, is essential.
inductive Cache : Slice I32 → I32 → Prop where
  | install (row : Slice I32) (size : 2 ≤ row.val.length) (i : Nat) (slot : i < 2) :
      Cache row row.val[i]!
  | keep {old row : Slice I32} {b : I32} (prior : Cache old b)
      (perm : row.val.Perm old.val) : Cache row b
  | refresh {old row : Slice I32} {b : I32} (prior : Cache old b)
      (perm : row.val.Perm old.val) (head : I32) (read : old.val[0]? = some head ∨
         old.val[1]? = some head) : Cache row head

theorem cache_member {r : Slice I32} {b : I32} (trace : Cache r b) : b ∈ r.val := by
  induction trace with
  | install row size i slot =>
    rw [getElem!_pos row.val i (by omega)]
    exact List.getElem_mem _
  | keep _ perm ih => exact perm.mem_iff.mpr ih
  | refresh _ perm _ hit _ =>
    apply perm.mem_iff.mpr
    rcases hit with e|e <;> exact List.mem_of_getElem? e

theorem cache_transition (row v : Slice I32) (f b : I32) (old : Cache row b)
    (size : 2 ≤ row.val.length) (watched : row.val[0]! = f ∨ row.val[1]! = f)
    (safe : ∀ l ∈ row.val, ValidLiteral v l) :
    sat.inspect_watch row v f ⦃ r =>
      Cache r.2 b ∧ Cache r.2 r.1.1 ∧ r.2.val[0]! = r.1.1 ∧
      (∀ w, r.1.2 = .Move w → r.2.val[1]! = w) ∧
      ((∀ w, r.1.2 ≠ .Move w) → r.2.val[1]! = f) ⦄ := by
  apply spec_mono (inspect_exact row v f size watched safe)
  rintro ⟨⟨k,act⟩,out⟩ ⟨perm,r,orient,head,action⟩
  change k = r.val[0]! at head
  change Outcome r v act out at action
  have first : row.val[0]? = some k ∨ row.val[1]? = some k := by
    rw [head,orient.2.2]
    split
    · right
      rw [getElem!_pos (row.val.swap 0 1) 0 (by simpa using (show 0 < row.val.length by omega)),
        List.getElem_swap,getElem?_pos row.val 1 (by omega)]
      simp [show 1 < row.val.length by omega]
    · left
      rw [getElem!_pos row.val 0 (by omega), getElem?_pos row.val 0 (by omega)]
  refine ⟨.keep old perm,.refresh old perm k first,?_,?_,?_⟩
  · change out.val[0]! = k
    rw [head]
    cases act with
    | Satisfied => rw [action.2]
    | Unit => rw [action.2.2]
    | Conflict => rw [action.2.2.2]
    | Move w =>
      obtain ⟨_,j,valid,_,swap,_⟩ := action
      have ne : 0 ≠ j.val := by have := valid.1.1; omega
      have big : 0 < r.val.length := by rw [orient.1.length_eq]; omega
      rw [swap,getElem!_pos (r.val.swap 1 j.val) 0 (by simpa using big),List.getElem_swap,
          getElem!_pos r.val 0 big]
      simp [ne]
  · intro w hw
    change act = .Move w at hw
    subst act
    obtain ⟨_,_,_,_,_,_,atSlot⟩ := action
    exact atSlot
  · intro unmoved
    change out.val[1]! = f
    cases act with
    | Satisfied => rw [action.2,orient.2.1]
    | Unit => rw [action.2.2,orient.2.1]
    | Conflict => rw [action.2.2.2,orient.2.1]
    | Move w => exact False.elim (unmoved w rfl)

def stored {A : Type} (s : sat.Search A) (w : sat.Watch) (row : Slice I32) :=
  ∃ lo hi : Usize, s.db.offsets.val[(index w.id).val]? = some lo ∧
    s.db.offsets.val[(index w.id).val+1]? = some hi ∧
    lo.val + 2 ≤ hi.val ∧ hi.val ≤ s.db.data.val.length ∧
    row.val = s.db.data.val.slice lo.val hi.val

theorem blocked_satisfied {A : Type} (ops : sat.Activity A) (event : Usize) (lit : I32)
    (s : sat.Search A) (a : Interval) (w : sat.Watch)
    (work : a.start.val < a.end.val) (slot : a.start.val < s.watches.data.val.length)
    (entry : s.watches.data.val[a.start.val] = w)
    (row : Slice I32) (backing : stored s w row) (cache : Cache row w.other)
    (valid : ValidLiteral s.values.slice w.other)
    (hit : s.values.val[(variableOf w.other).val]'valid.1 = w.other)
    (model : Nat → Bool) (agrees : extendsValues s.values.slice model) :
    sat.Search.propagate_watches_loop.body ops event lit s a ⦃ result =>
      stored s w row ∧ satisfies model row.val ∧ ∃ j : Usize, j.val = a.start.val+1 ∧
        result = cont (s,{a with start := j}) ⦄ := by
  apply spec_mono (blocker_exact ops event lit s a w work slot entry valid.1 hit)
  intro result step
  refine ⟨backing,⟨w.other,cache_member cache,?_⟩,step⟩
  have read : s.values.slice.val[(variableOf w.other).val]! = w.other := by
    rw [getElem!_pos s.values.slice.val _ valid.1]
    exact hit
  unfold trueAt
  rw [agrees _ valid.1 _,read]
  rw [read]
  exact fun hz => valid.2.2 (IScalar.eq_of_val_eq (by simpa using hz))


-- Integer multiples of the smallest subnormal, including the overflow
-- sentinel. Only the nonnegative encoding interval is used by scores.
theorem pack_normal (q g : Nat) (lo : 2^52 ≤ q) (hi : q < 2^53) :
    units (2^52 * (g+1) + (q-2^52)) = q * 2^g := by
  have small : q-2^52 < 2^52 := by omega
  unfold units
  rw [Nat.mul_add_div (by decide),Nat.div_eq_of_lt small,Nat.mul_add_mod,Nat.mod_eq_of_lt small]
  simp
  omega

theorem pack_carry (g : Nat) : ∃ w, units w = 2^53 * 2^g := by
  refine ⟨_, (pack_normal (2^52) (g+1) (by decide) (by decide)).trans ?_⟩
  rw [Nat.pow_succ 2 g]
  ring

theorem pack_grid (g q : Nat) (bound : q ≤ 2^53) :
    ∃ w, units w = q * 2^g := by
  induction g generalizing q
  all_goals
    by_cases high : 2^52 ≤ q
    · by_cases carry : q = 2^53
      · subst q
        apply pack_carry
      · exact ⟨_,pack_normal q _ high (by omega)⟩
  · exact ⟨q,by simp only [units,Nat.div_eq_of_lt (show q < 2^52 by omega),
      Nat.mod_eq_of_lt (show q < 2^52 by omega)]; simp⟩
  · rename_i g ih
    obtain ⟨w,hw⟩ := ih (q*2) (by omega)
    exact ⟨w,by rw [hw, Nat.pow_succ]; ring⟩

theorem significand_limit (n k : Nat) :
    nearestEven n (2^k * 2^(n.log2-k-52)) ≤ 2^53 := by
  have ex : n.log2+1 ≤ 53 + (k + (n.log2-k-52)) := by omega
  have lt : n / (2^k * 2^(n.log2-k-52)) < 2^53 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [← Nat.pow_add,← Nat.pow_add]
    exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) ex)
  unfold nearestEven
  dsimp only
  split <;> omega

set_option exponentiation.threshold 4096 in
theorem rounded_encoding (n k : Nat) :
    ∃! w, w ≤ 2047*2^52 ∧ units w = roundUnits n k := by
  have inf : units (2047*2^52) = infinityUnits := by decide +kernel
  obtain ⟨w,hw⟩ := pack_grid (n.log2-k-52) _ (significand_limit n k)
  unfold roundUnits
  dsimp only
  rw [← hw,← inf]
  by_cases small : w ≤ 2047*2^52
  · have le : units w ≤ units (2047*2^52) :=
      (Nat.eq_or_lt_of_le small).elim (fun h => by rw [h]) (fun h => (units_strict _ _ h).le)
    rw [min_eq_right le]
    exact ⟨w,⟨small,rfl⟩,fun x h => (unique_bits x w).mp h.2⟩
  · rw [min_eq_left (units_strict _ _ (Nat.lt_of_not_ge small)).le]
    exact ⟨_,⟨le_rfl,rfl⟩,fun x h => (unique_bits x _).mp h.2⟩


def respects (v : Int → Prop) (values : _root_.Array Entry) :=
  ∀ l, falseIn values l = true → ¬v l

theorem unit_forced {v : Int → Prop} {values : _root_.Array Entry}
    {db : _root_.Array Clause} {depth : Nat} {e : Entry}
    (valid : models v db) (old : respects v values)
    (push : checkPush db values depth e = true) (why : e.reason ≠ 0) : v e.lit := by
  simp only [checkPush,Bool.and_eq_true,beq_iff_eq,ite_eq_right why,
    Option.any_eq_true,List.all_eq_true,Bool.or_eq_true] at push
  obtain ⟨_,_,c,hit,_,every⟩ := push
  obtain ⟨l,mem,ok⟩ := valid c (Array.mem_of_getElem? hit)
  rcases every l mem with eq|bad
  · rwa [← eq]
  · exact (old l bad ok).elim

def refuted (values : _root_.Array Entry) (c : Clause) := ∀ l ∈ c, falseIn values l = true

theorem step_refuted {values : _root_.Array Entry} {c : Clause}
    {link : Link} (old : refuted values c) (why : legalReason values link = true) :
    refuted values (resolveRow c link) := by
  simp only [legalReason,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at why
  intro l mem
  simp only [resolveRow,List.mem_eraseDups,List.mem_append,List.mem_filter,bne_iff_ne] at mem
  rcases mem with ⟨hit,_⟩ | ⟨hit,ne⟩
  · exact old l hit
  · exact ((why.2 l hit).resolve_left ne).1

theorem path_refuted {values : _root_.Array Entry} {c out top : Clause} {prune : Bool}
    {steps : List Link} (old : refuted values c)
    (why : ∀ s ∈ steps, legalReason values s = true)
    (run : derive top prune c steps = some out) : refuted values out := by
  induction steps generalizing c with
  | nil => simp [derive] at run; rwa [← run]
  | cons step rest ih =>
    rw [derive] at run
    split at run
    · exact ih (step_refuted old (why step (by simp))) (fun l h => why l (by simp [h])) run
    · contradiction

theorem published_refuted {values : _root_.Array Entry} {top c learned : Clause}
    {steps prune : List Link} {p : Int} (initial : refuted values c)
    (why : ∀ s ∈ steps ++ prune, legalReason values s = true)
    (accepted : checkLearn top c steps p prune learned = true) :
    refuted values learned := by
  unfold checkLearn at accepted
  cases hc : derive top false c steps with
  | none => simp [hc] at accepted
  | some cut =>
    cases hr : derive top true cut prune with
    | none => simp [hc,hr] at accepted
    | some row =>
      by_cases one : current top cut = [p]
      · simp [hc,one,hr,sameMembers] at accepted
        have mid := path_refuted initial (fun x h => why x (List.mem_append_left _ h)) hc
        have final := path_refuted mid (fun x h => why x (List.mem_append_right _ h)) hr
        intro l mem
        exact final l (by grind)
      · simp [hc,one] at accepted

-- Values records the assignments after each successful check. Pop restores
-- the exact prefix. Publication extends the database monotonically, so
-- reasons recorded before learning stay valid after backtracking.
def record (v : _root_.Array Entry) (e : Entry) := v.set! e.lit.natAbs e

theorem record_respects {v : Int → Prop} (coherent : ∀ x, v x → ¬v (-x))
    {values : _root_.Array Entry} {e : Entry} (old : respects v values)
    (sat : v e.lit) : respects v (record values e) := by
  intro x hx
  simp only [falseIn,record,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq] at hx
  obtain ⟨ne,hit,mem,eq⟩ := hx
  by_cases same : e.lit.natAbs = x.natAbs
  · have hitEq : hit = e := by grind
    rw [hitEq] at eq
    exact fun pos => coherent x pos (eq ▸ sat)
  · apply old x
    simp only [falseIn,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq]
    exact ⟨ne,hit,by grind,eq⟩

theorem constant_edge (edge bit : Bool) :
    (edge ^^ (true ^^ bit)) = (edge == bit) := by
  cases edge <;> cases bit <;> rfl


-- Keep the database at assignment time. Later clauses only strengthen the
-- database and cannot invalidate the implication already checked.
inductive Prefix (base : _root_.Array Clause) :
    _root_.Array Entry → Nat → List Int → Prop where
  | empty (size : Nat) : Prefix base (.replicate size default) 0 []
  | push {values depth decisions db e}
      (past : Prefix base values depth decisions)
      (history : Session base db) (checked : checkPush db values depth e = true) :
      Prefix base (record values e) e.level
        (if e.reason = 0 then e.lit :: decisions else decisions)

theorem prefix_depth {base : _root_.Array Clause} {values : _root_.Array Entry}
    {depth : Nat} {decisions : List Int} (past : Prefix base values depth decisions) :
    depth = decisions.length := by
  induction past with
  | empty => rfl
  | @push _ _ _ _ e _ _ check ih =>
    by_cases dec : e.reason = 0 <;> simp [checkPush,dec] at check ⊢
    · exact check.2.2.trans (by omega)
    · exact check.2.2.1.trans ih

theorem prefix_safe {base : _root_.Array Clause} {values : _root_.Array Entry}
    {depth : Nat} {decisions : List Int} (past : Prefix base values depth decisions)
    (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x))
    (sat : models v base) (assumed : ∀ l ∈ decisions, v l) :
    respects v values := by
  induction past with
  | empty size =>
    intro x hx
    simp [falseIn,Array.getElem?_replicate,Option.any_eq_true] at hx
    have zero : (0 : Int) = -x := hx.2.2
    omega
  | @push values depth decisions db e previous history checked ih =>
    by_cases dec : e.reason = 0
    · rw [ite_eq_left dec] at assumed
      have old := ih (fun l h => assumed l (List.mem_cons_of_mem _ h))
      exact record_respects coherent old (assumed _ (List.mem_cons_self ..))
    · rw [ite_eq_right dec] at assumed
      have old := ih assumed
      have forced := unit_forced ((learning_chain v coherent history).mpr sat) old checked dec
      exact record_respects coherent old forced

theorem root_unsat {base db : _root_.Array Clause} {values : _root_.Array Entry}
    {decisions : List Int} (past : Prefix base values 0 decisions)
    (history : Session base db) {c : Clause} (conflict : c ∈ db)
    (empty : refuted values c) (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x)) :
    ¬ models v base := by
  intro sat
  have nil := List.eq_nil_of_length_eq_zero (prefix_depth past).symm
  have old := prefix_safe past v coherent sat (by simp [nil])
  obtain ⟨l,mem,ok⟩ := (learning_chain v coherent history).mpr sat c conflict
  exact old l (empty l mem) ok


theorem normal_same {a b : Clause} (v : Int → Prop)
    (same : sameMembers a b = true) : holdsClause v a ↔ holdsClause v b := by
  simp [sameMembers] at same
  unfold holdsClause
  grind

theorem empty_unsat (v : Int → Prop) {db : _root_.Array Clause} (nil : [] ∈ db) :
    ¬ models v db := by
  intro model
  obtain ⟨_,mem,_⟩ := model [] nil
  simp at mem

theorem opposite_unsat (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x))
    {db : _root_.Array Clause} (l : Int) (a b : Clause) (ha : a ∈ db) (hb : b ∈ db)
    (pos : sameMembers [l] a = true) (neg : sameMembers [-l] b = true) : ¬models v db := by
  intro model
  have yes := (normal_same v pos).mpr (model a ha)
  have no := (normal_same v neg).mpr (model b hb)
  simp [holdsClause] at yes no
  exact coherent l yes no

-- Little-endian graph edges. A missing high bit of the selector is false.
def constantMatch : List Bool → List Bool → Bool
  | _, [] => true
  | [], b::bs => (false ^^ (true ^^ b)) && constantMatch [] bs
  | x::xs, b::bs => (x ^^ (true ^^ b)) && constantMatch xs bs

theorem constant_match (xs bs : List Bool) (covers : xs.length ≤ bs.length) :
    constantMatch xs bs = true ↔ xs ++ List.replicate (bs.length-xs.length) false = bs := by
  induction bs generalizing xs with
  | nil => simp at covers; simp [covers,constantMatch]
  | cons b bs ih =>
    cases xs with
    | nil =>
      have rest := ih [] (by simp)
      simp [constantMatch,List.replicate_succ] at rest ⊢
      grind
    | cons x xs =>
      simp at covers
      simp [constantMatch,ih xs covers]


def represents (n : Nat) := ∃! w, w ≤ 2047*2^52 ∧ units w = n

set_option exponentiation.threshold 4096 in
theorem inf_encoding : represents infinityUnits := by
  have h : units (2047*2^52) = infinityUnits := by decide +kernel
  exact ⟨_,⟨le_rfl,h⟩,fun x hx => (unique_bits x _).mp (hx.2.trans h.symm)⟩

set_option exponentiation.threshold 4096 in
theorem score_encoding (a b : Nat) :
    (∃! w, w ≤ 2047*2^52 ∧ scoreMatch "ADD" [a,b,w] = true) ∧
    (∃! w, w ≤ 2047*2^52 ∧ scoreMatch "INSERT" [a,w] = true) ∧
    (∃! w, w ≤ 2047*2^52 ∧ scoreMatch "GROW" [a,w] = true) ∧
    (∃! w, w ≤ 2047*2^52 ∧ scoreMatch "SCALE" [a,w] = true) ∧
    (∃! w, w ≤ 2047*2^52 ∧ scoreMatch "BUMP" [a,w] = true) := by
  have grow : represents (grow64 (units a)) := by
    unfold grow64
    split
    · exact inf_encoding
    · exact rounded_encoding _ _
  have scale (x : Nat) : represents (shrink64 x) := by
    unfold shrink64
    split
    · exact inf_encoding
    · exact rounded_encoding _ _
  simp only [scoreMatch,beq_iff_eq]
  refine ⟨rounded_encoding _ _,rounded_encoding _ _,grow,scale _,?_⟩
  by_cases large : above64 (grow64 (units a)) = true
  · simp only [ite_eq_left large]
    exact scale _
  · simp only [ite_eq_right large]
    exact grow

-- An unassigned slot in a checked prefix is the whole default entry.
-- Clearing a pushed slot must restore reason, level and rank as well.
def vacant (values : _root_.Array Entry) :=
  ∀ (i : Nat) (e : Entry), values[i]? = some e → e.lit = 0 → e = default

theorem clean_slots {base : _root_.Array Clause} {values : _root_.Array Entry}
    {depth : Nat} {decisions : List Int} (past : Prefix base values depth decisions) :
    vacant values := by
  induction past with
  | empty =>
    intro i e hit _
    simp [Array.getElem?_replicate] at hit
    exact hit.2.symm
  | @push values depth decisions db e _ _ check ih =>
    intro i x hit zero
    simp only [record,Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hit
    split at hit
    · split at hit
      · have nz : e.lit ≠ 0 := by
          simp only [checkPush,Bool.and_eq_true,bne_iff_ne] at check
          exact check.1.1
        exact (nz ((Option.some.inj hit) ▸ zero)).elim
      · contradiction
    · exact ih i x hit zero

theorem undo_exact {base db : _root_.Array Clause} {values : _root_.Array Entry}
    {depth : Nat} {decisions : List Int} {e : Entry}
    (past : Prefix base values depth decisions) (check : checkPush db values depth e = true) :
    (record values e).set! e.lit.natAbs default = values := by
  simp only [checkPush,Bool.and_eq_true,Option.any_eq_true,beq_iff_eq] at check
  obtain ⟨old,hit,zero⟩ := check.1.2
  have blank := clean_slots past _ _ hit zero
  have valid := (Array.getElem?_eq_some_iff.mp hit).1
  apply Array.ext_getElem?
  intro j
  simp only [record,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds]
  by_cases h : e.lit.natAbs = j
  · subst j
    simp only [ite_eq_left valid,ite_true,hit,blank]
  · simp only [ite_eq_right h]


-- The actual clear operation does not carry a saved copy of the old
-- values array. Recover that array from a checked history, even if the
-- database grew since the assignment.
def layer : List Entry → Nat
  | [] => 0
  | e::_ => e.level

def choices : List Entry → List Int
  | [] => []
  | e::past => if e.reason = 0 then e.lit :: choices past else choices past

inductive Stack (base : _root_.Array Clause) :
    List Entry → _root_.Array Entry → Prop where
  | init (n : Nat) : Stack base [] (.replicate n default)
  | save {trail values db e} (past : Stack base trail values)
      (history : Session base db) (check : checkPush db values (layer trail) e = true) :
      Stack base (e :: trail) (record values e)

theorem stack_prefix {base : _root_.Array Clause} {trail : List Entry}
    {values : _root_.Array Entry} (run : Stack base trail values) :
    Prefix base values (layer trail) (choices trail) := by
  induction run with
  | init n => exact .empty n
  | save _ h c ih => exact .push ih h c

inductive Execution (base : _root_.Array Clause) :
    _root_.Array Clause → List Entry → _root_.Array Entry → Prop where
  | start (n : Nat) : Execution base base [] (.replicate n default)
  | assign {db trail values e} (past : Execution base db trail values)
      (check : checkPush db values (layer trail) e = true) :
      Execution base db (e :: trail) (record values e)
  | publish {db trail values top c idx links p prune row}
      (past : Execution base db trail values)
      (accepted : accept db top c idx links p prune row = true) :
      Execution base (db.push row) trail values
  | pop {db trail values e} (past : Execution base db (e :: trail) values) :
      Execution base db trail (values.set! e.lit.natAbs default)

theorem all_prefixes {base db : _root_.Array Clause} {trail : List Entry}
    {values : _root_.Array Entry} (run : Execution base db trail values) :
    Session base db ∧ Stack base trail values := by
  induction run with
  | start n => exact ⟨.start _,.init n⟩
  | assign _ check ih => exact ⟨ih.1,.save ih.2 ih.1 check⟩
  | publish _ accepted ih => exact ⟨.append ih.1 accepted,ih.2⟩
  | pop _ ih =>
    refine ⟨ih.1,?_⟩
    cases ih.2 with
    | save old history check =>
      rw [undo_exact (stack_prefix old) check]
      exact old

theorem execution_safe {base db : _root_.Array Clause} {trail : List Entry}
    {values : _root_.Array Entry} (run : Execution base db trail values)
    (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x)) :
    (models v db ↔ models v base) ∧ layer trail = (choices trail).length ∧
    vacant values ∧ (models v base → (∀ x ∈ choices trail, v x) → respects v values) := by
  obtain ⟨history,stack⟩ := all_prefixes run
  have pre := stack_prefix stack
  exact ⟨learning_chain v coherent history,prefix_depth pre,clean_slots pre,
    prefix_safe pre v coherent⟩

-- This is exactly the order-sensitive normalization relation: skip
-- tautologies and preserve the literal set of every other input row.
inductive Prepared : List Clause → List Clause → Prop where
  | nil : Prepared [] []
  | taut {a raw rows} (previous : Prepared raw rows) (l : Int)
      (pos : l ∈ a) (neg : -l ∈ a) : Prepared (a::raw) rows
  | keep {a b raw rows} (previous : Prepared raw rows) (ok : sameMembers a b = true) :
      Prepared (a::raw) (b::rows)

theorem prepared_models {raw rows : List Clause} (run : Prepared raw rows)
    (v : Int → Prop) (total : ∀ x, x ≠ 0 → v x ∨ v (-x))
    (legal : ∀ a ∈ raw, (0 : Int) ∉ a) :
    (∀ c ∈ raw, holdsClause v c) ↔ (∀ c ∈ rows, holdsClause v c) := by
  induction run with
  | nil => rfl
  | @taut a raw rows _ l pos neg ih =>
    have sat : holdsClause v a := by
      have ne : l ≠ 0 := fun h => legal a (by simp) (h ▸ pos)
      rcases total l ne with yes|no
      · exact ⟨l,pos,yes⟩
      · exact ⟨-l,neg,no⟩
    specialize ih (fun c h => legal c (List.mem_cons_of_mem _ h))
    simp only [List.forall_mem_cons,sat,true_and,ih]
  | keep _ ok ih =>
    specialize ih (fun c h => legal c (List.mem_cons_of_mem _ h))
    simp only [List.forall_mem_cons,normal_same v ok,ih]

theorem raw_conflict {raw : List Clause} {base db : _root_.Array Clause}
    {trail : List Entry} {values : _root_.Array Entry} {c : Clause}
    (prepared : Prepared raw base.toList) (run : Execution base db trail values)
    (root : layer trail = 0) (conflict : c ∈ db) (lost : refuted values c)
    (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x))
    (total : ∀ x, x ≠ 0 → v x ∨ v (-x)) (legal : ∀ a ∈ raw, (0 : Int) ∉ a) :
    ¬ (∀ a ∈ raw, holdsClause v a) := by
  obtain ⟨history,stack⟩ := all_prefixes run
  have pre := stack_prefix stack
  rw [root] at pre
  intro sat
  apply root_unsat pre history conflict lost v coherent
  have normalized := (prepared_models prepared v total legal).mp sat
  exact fun a ha => normalized a (by simpa using ha)

#print axioms reason_step
#print axioms cut_sizes
#print axioms reason_loop
#print axioms reason_exact
#print axioms production_pick
#print axioms cache_member
#print axioms cache_transition
#print axioms blocked_satisfied
#print axioms pack_normal
#print axioms pack_carry
#print axioms pack_grid
#print axioms significand_limit
#print axioms rounded_encoding
#print axioms unit_forced
#print axioms step_refuted
#print axioms path_refuted
#print axioms published_refuted
#print axioms record_respects
#print axioms constant_edge
#print axioms prefix_depth
#print axioms prefix_safe
#print axioms root_unsat
#print axioms normal_same
#print axioms empty_unsat
#print axioms opposite_unsat
#print axioms constant_match
#print axioms inf_encoding
#print axioms score_encoding
#print axioms clean_slots
#print axioms undo_exact
#print axioms stack_prefix
#print axioms all_prefixes
#print axioms execution_safe
#print axioms prepared_models
#print axioms raw_conflict

end Reachable
