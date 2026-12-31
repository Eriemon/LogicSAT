import test_translation

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace SearchChain

-- No growth or threshold law is required. In particular the proof does
-- not distribute floating-point multiplication over addition.
def operations {A : Type} (add : A → A → A) (grow shrink : A → A)
    (large : A → Bool) : sat.Activity A :=
  ⟨⟨{ clone := fun a => ok a }⟩, fun a b => ok (add a b), fun a => ok (grow a),
    fun a => ok (large a), fun a => ok (shrink a)⟩

def Scaled {A : Type} (f : A → A) (original : List A) (st : Slice A × Usize) :=
  st.2.val ≤ original.length ∧ st.1.val.length = original.length ∧
  ∀ j (hj : j < st.1.val.length) (ho : j < original.length),
    st.1.val[j] = if j < st.2.val then f original[j] else original[j]

theorem scale_all {A : Type} (add : A → A → A) (grow shrink : A → A)
    (large : A → Bool) (s : Slice A) :
    sat.next_bump_loop (operations add grow shrink large) s 0#usize ⦃ out =>
      out.val = s.val.map shrink ⦄ := by
  unfold sat.next_bump_loop
  apply loop.spec_decr_nat (fun st => s.val.length - st.2.val) (Scaled shrink s.val)
  · rintro ⟨v,i⟩ state
    change i.val ≤ s.val.length ∧ v.val.length = s.val.length ∧ _ at state
    obtain ⟨bound,len,prior⟩ := state
    simp only [sat.next_bump_loop.body,operations,bind_ok]
    split
    next lt =>
      have valid : i.val < v.val.length := lt
      apply spec_bind (Slice.index_usize_spec v i valid)
      intro item eq
      apply spec_bind (Slice.update_spec v i (shrink item) valid)
      intro w hw
      subst w
      apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro k hk
      have hk' : k.val = i.val + 1 := by simpa using hk
      rw [spec_ok]
      refine ⟨⟨show k.val ≤ s.val.length by omega, ?_, ?_⟩, show s.val.length - k.val < s.val.length - i.val by omega⟩
      · simp [len]
      · intro j hj ho
        change (v.set i (shrink item)).val[j] = if j < k.val then _ else _
        simp only [Slice.set_val_eq, List.getElem_set]
        by_cases same : i.val = j
        · subst j
          have old : v.val[i.val] = s.val[i.val]'(by omega) := by
            simpa using prior i.val valid (by omega)
          simp [eq,old,hk']
        · rw [ite_eq_right same]
          have prev := prior j (show j < v.val.length by omega) ho
          simpa only [show j < k.val ↔ j < i.val by omega] using prev
    next stop =>
      have final : i.val = s.val.length := by scalar_tac
      rw [spec_ok]
      apply List.ext_getElem (by simp [len])
      intro j hj hm
      rw [List.getElem_map]
      simpa [show j < i.val by omega] using prior j hj (by omega)
  · exact ⟨by simp,rfl,fun j _ _ => by simp⟩

theorem rescale_exact {A : Type} (add : A → A → A) (grow shrink : A → A)
    (large : A → Bool) (s : Slice A) (bump : A) :
    sat.next_bump (operations add grow shrink large) s bump ⦃ out =>
      (out.1, out.2.val) = if large (grow bump)
        then (shrink (grow bump), s.val.map shrink)
        else (grow bump, s.val) ⦄ := by
  unfold sat.next_bump
  simp only [operations, bind_ok]
  split
  · apply spec_bind (scale_all add grow shrink large s)
    intro scores eq
    simp [eq]
  · simp

-- Values are multiples of 2^(-1074). The next binade above the largest
-- finite number is a sentinel for positive infinity. There is no NaN
-- input in the reference domain (only nonnegative sums and positive factors).
def nearestEven (n d : Nat) :=
  let q := n / d
  let r := n % d
  if 2*r < d ∨ (2*r = d ∧ q%2 = 0) then q else q+1

theorem rounded_distance (n d : Nat) (pos : 0 < d) :
    let q := nearestEven n d
    2*n ≤ 2*(d*q) + d ∧ 2*(d*q) ≤ 2*n + d ∧
    ((2*n = 2*(d*q) + d ∨ 2*(d*q) = 2*n + d) → q%2 = 0) := by
  have rem := Nat.mod_lt n pos
  have identity := Nat.mod_add_div n d
  simp only [nearestEven]
  split
  · omega
  · rw [Nat.mul_add, Nat.mul_one]
    omega

def infinityUnits : Nat := 2^2098

-- Round the exact value n / 2^k (in minimum-subnormal units) directly
-- to 53 significant bits. The subnormal grid has step one.
def roundUnits (n k : Nat) :=
  let gap := 2^(n.log2 - k - 52)
  min infinityUnits (nearestEven n (2^k * gap) * gap)

def grow64 (n : Nat) :=
  if n = infinityUnits then infinityUnits else roundUnits (n * 4661225614328463) 52

def shrink64 (n : Nat) :=
  if n = infinityUnits then infinityUnits else roundUnits (n * 4586997231980143) 351

def above64 (n : Nat) : Bool := decide (n > 8843436600416711 * 2^(246+1074))

def plus64 (x y : Nat) := roundUnits (x+y) 0

theorem rescale_units (s : Slice Nat) (b : Nat) :
    sat.next_bump (operations plus64 grow64 shrink64 above64) s b ⦃ out =>
      (out.1,out.2.val) = if above64 (grow64 b)
        then (shrink64 (grow64 b),s.val.map shrink64) else (grow64 b,s.val) ⦄ :=
  rescale_exact plus64 grow64 shrink64 above64 s b

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 4096 in
theorem underflow_tie :
    roundUnits 1 1 = 0 ∧ roundUnits 3 1 = 2 ∧ shrink64 1 = 0 := by decide +kernel

-- Executable cross-check, separate from the kernel-checked theorems.
def firstRescale : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, b =>
    let next := grow64 b
    if above64 next then some 1 else (firstRescale fuel next).map Nat.succ

#guard firstRescale 6100 (2^1074) == some 6024
#eval firstRescale 6100 (2^1074)

open alloc.vec
theorem record_exact {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (lit : I32) (why : Option Usize)
    (valid : (index (magnitude lit)).val < s.values.val.length)
    (unused : s.values.val[(index (magnitude lit)).val] = 0#i32)
    (cause : (index (magnitude lit)).val < s.cause.val.length)
    (level : (index (magnitude lit)).val < s.level.val.length)
    (room : s.log.val.length < Usize.max) :
    sat.Search.record ops s lit why ⦃ out =>
      ∃ trail : Vec Usize,
        trail.val = s.log.val ++ [index (magnitude lit)] ∧
        out = { s with
          values := s.values.set (index (magnitude lit)) lit
          cause := s.cause.set (index (magnitude lit)) why
          level := s.level.set (index (magnitude lit)) s.depth
          log := trail } ⦄ := by
  simp only [sat.Search.record,unsigned_abs_correct,lift,bind_ok,
    Vec.index_slice_index,Vec.index_mut_slice_index]
  apply spec_bind (Vec.index_usize_spec s.values _ valid)
  intro v hv
  apply spec_bind (massert_spec _ (hv.trans unused))
  intro _ _
  apply spec_bind (Vec.index_mut_usize_spec s.cause _ cause)
  rintro ⟨_,putReason⟩ hr
  apply spec_bind (Vec.index_mut_usize_spec s.level _ level)
  rintro ⟨_,putLevel⟩ hl
  apply spec_bind (Vec.index_mut_usize_spec s.values _ valid)
  rintro ⟨_,putValue⟩ ha
  apply spec_bind (Vec.push_spec s.log _ room)
  intro trail ht
  simp only [uncurry'_pair] at hr hl ha
  rw [spec_ok]
  exact ⟨trail,ht,by rw [hr.2,hl.2,ha.2]⟩

abbrev addr (w : sat.Watch) := index (magnitude w.other)

-- Reference execution over absolute offsets. No constructor permits a
-- false watch to be skipped, or a satisfied literal to be assigned again.
inductive Visited {A : Type} (s : sat.Search A) (start : Nat) :
    Nat → sat.Search A → Prop where
  | initial : Visited s start start s
  | held {i t w} (past : Visited s start i t)
      (atSlot : s.binary.data.val[i]? = some w)
      (nonzero : w.other ≠ 0#i32)
      (holds : t.values.val[(addr w).val]? = some w.other) :
      Visited s start (i+1) t
  | forced {i t w} (past : Visited s start i t)
      (atSlot : s.binary.data.val[i]? = some w)
      (unset : t.values.val[(addr w).val]? = some 0#i32)
      (trail : Vec Usize) (append : trail.val = t.log.val ++ [addr w]) :
      Visited s start (i+1) { t with
        values := t.values.set (addr w) w.other
        cause := t.cause.set (addr w) (some (index w.id))
        level := t.level.set (addr w) t.depth
        log := trail }

def Complete {A : Type} (s : sat.Search A) (lo hi : Nat) (out : Option Usize × sat.Search A) :=
  match out.1 with
  | none => Visited s lo hi out.2
  | some id => ∃ i < hi, Visited s lo i out.2 ∧ ∃ w : sat.Watch,
      s.binary.data.val[i]? = some w ∧ id = index w.id ∧
      ∃ v : I32, out.2.values.val[(addr w).val]? = some v ∧ v ≠ 0#i32 ∧ v ≠ w.other

def InBounds {A : Type} (s : sat.Search A) (lo hi : Nat) :=
  lo ≤ hi ∧ hi ≤ s.binary.data.val.length ∧ s.log.val.length + (hi - lo) ≤ Usize.max ∧
  ∀ i, lo ≤ i → i < hi → ∀ w : sat.Watch, s.binary.data.val[i]? = some w →
    (addr w).val < s.values.val.length ∧ (addr w).val < s.cause.val.length ∧
    (addr w).val < s.level.val.length

theorem binary_loop {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (r : core.ops.range.Range Usize) (bounds : InBounds s r.start.val r.end.val) :
    sat.Search.propagate_binary_loop ops s r ⦃ Complete s r.start.val r.end.val ⦄ := by
  obtain ⟨lo,hi,room,safe⟩ := bounds
  unfold sat.Search.propagate_binary_loop
  apply loop.spec_decr_nat (fun p => r.end.val - p.2.start.val) (fun p =>
    let t := p.1
    let i := p.2.start.val
    Visited s r.start.val i t ∧ r.start.val ≤ i ∧ i ≤ r.end.val ∧ p.2.end = r.end ∧
    t.binary = s.binary ∧ t.log.val.length + (r.end.val - i) ≤ Usize.max ∧
    t.values.val.length = s.values.val.length ∧ t.level.val.length = s.level.val.length ∧
    t.cause.val.length = s.cause.val.length)
  · rintro ⟨t,⟨i,e⟩⟩ inv
    simp only at inv
    obtain ⟨past,low,high,last,db,space,vs,levels,causes⟩ := inv
    subst e
    simp only [sat.Search.propagate_binary_loop.body,Vec.index_slice_index,lift,bind_ok]
    split
    next lt =>
      have inside : i.val < r.end.val := lt
      have valid := Nat.lt_of_lt_of_le inside hi
      rw [db]
      apply spec_bind (Vec.index_usize_spec s.binary.data i valid)
      intro w hw
      have atSlot : s.binary.data.val[i.val]? = some w := by rw [getElem?_pos s.binary.data.val i.val valid,hw]
      obtain ⟨a,b,c⟩ := safe _ low inside w atSlot
      rw [← vs] at a
      rw [← causes] at b
      rw [← levels] at c
      simp only [unsigned_abs_correct,bind_ok]
      apply spec_bind (Vec.index_usize_spec t.values (addr w) a)
      intro v hv
      have value : t.values.val[(addr w).val]? = some v := by rw [getElem?_pos t.values.val (addr w).val a,hv]
      split
      next free =>
        apply spec_bind (record_exact ops t w.other (some (index w.id)) a
          (hv.symm.trans free) b c (by omega))
        intro u post
        obtain ⟨trail,append,update⟩ := post
        subst u
        apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro j hj
        have eq : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        have forced := Visited.forced past atSlot (free ▸ value) trail append
        refine ⟨⟨?_,show r.start.val ≤ j.val by omega,show j.val ≤ r.end.val by omega,
          rfl,db,?_,?_,?_,?_⟩,show r.end.val-j.val < r.end.val-i.val by omega⟩
        · simp only [eq]
          exact forced
        · change trail.val.length + (r.end.val - j.val) ≤ Usize.max
          rw [append,List.length_append,List.length_singleton]
          omega
        · simpa using vs
        · simpa using levels
        · simpa using causes
      next assigned =>
        split
        next bad =>
          rw [spec_ok]
          exact ⟨i.val,inside,past,w,atSlot,rfl,v,value,assigned,by simpa using bad⟩
        next good =>
          have same : v = w.other := by
            apply IScalar.eq_of_val_eq
            simpa using good
          apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          intro j hj
          have eq : j.val = i.val + 1 := by simpa using hj
          rw [spec_ok]
          have keep := Visited.held past atSlot (fun zero => assigned (same.trans zero)) (same ▸ value)
          refine ⟨⟨?_,show r.start.val ≤ j.val by omega,show j.val ≤ r.end.val by omega,
            rfl,db,show t.log.val.length + (r.end.val - j.val) ≤ Usize.max by omega,
            vs,levels,causes⟩,show r.end.val-j.val < r.end.val-i.val by omega⟩
          simp only [eq]
          exact keep
    next stop =>
      have eq : i.val = r.end.val := by scalar_tac
      rw [spec_ok]
      exact eq ▸ past
  · exact ⟨.initial, Nat.le_refl _, lo, rfl, rfl, room, rfl, rfl, rfl⟩

theorem binary_exact {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (event : Usize) (span : sat.Span)
    (valid : event.val < s.binary.spans.val.length)
    (entry : s.binary.spans.val[event.val] = span)
    (bounds : InBounds s span.start.val (span.start.val + span.len.val)) :
    sat.Search.propagate_binary ops s event ⦃
      Complete s span.start.val (span.start.val + span.len.val) ⦄ := by
  simp only [sat.Search.propagate_binary,sat.WatchLists.span,
    Vec.index_slice_index,lift,bind_ok,Std.bind_assoc]
  apply spec_bind (Vec.index_usize_spec s.binary.spans event valid)
  intro sp eq
  rw [entry] at eq
  subst sp
  have fits := bounds.2.1
  apply spec_bind (UScalar.add_spec (x := span.start) (y := UScalar.cast .Usize span.len)
    (by scalar_tac))
  intro stop last
  rw [U32.cast_Usize_val_eq] at last
  have room : InBounds s span.start.val stop.val := by rw [last]; exact bounds
  apply spec_mono (binary_loop ops s ⟨span.start,stop⟩ room)
  intro result h
  change Complete s span.start.val stop.val result at h
  rw [last] at h
  exact h

def supported (levels : Vec Usize) (marks : Vec Bool) (x : Usize) (lit : I32) :=
  let v := index (magnitude lit)
  v = x ∨ levels.val[v.val]! = 0#usize ∨ marks.val[v.val]! = true

-- Minimality is not assumed. The production test must return false
-- whenever a nonroot antecedent outside the current cut is encountered.
theorem redundancy_exact (levels : Vec Usize) (marks : Vec Bool) (x : Usize)
    (row : Slice I32) (safe : ∀ j, j < row.val.length →
      (index (magnitude (row.val[j]!))).val < levels.val.length ∧
      (index (magnitude (row.val[j]!))).val < marks.val.length) :
    sat.Search.redundant_loop levels marks x row 0#usize ⦃ okFlag =>
      okFlag = true ↔ ∀ j, j < row.val.length → supported levels marks x row.val[j]! ⦄ := by
  let good := fun j : Nat => supported levels marks x row.val[j]!
  let inv := Translation.Prefix 0 row.val.length good
  let post := fun b : Bool => b = true ↔ ∀ j, j < row.val.length → good j
  unfold sat.Search.redundant_loop
  apply loop.spec_decr_nat (fun i => row.val.length - i.val) inv
  · intro i state
    simp only [sat.Search.redundant_loop.body,Vec.index_slice_index]
    split
    next small =>
      have valid : i.val < row.val.length := small
      have advance (h : good i.val) :
          (do let j ← i + 1#usize; ok (cont j)) ⦃ c =>
            match c with
            | done b => post b
            | cont k => inv k ∧ row.val.length - k.val < row.val.length - i.val ⦄ := by
        apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro j hj
        have step : j.val = i.val + 1 := by simpa using hj
        rw [spec_ok]
        refine ⟨⟨Nat.zero_le _,by omega,?_⟩,by omega⟩
        intro k nonneg lt
        by_cases same : k = i.val
        · exact same.symm ▸ h
        · exact state.2.2 k nonneg (by omega)
      apply spec_bind (Slice.index_usize_spec row i valid)
      intro l hl
      have read : row.val[i.val]! = l := by rw [getElem!_pos row.val i.val valid,hl]
      have lim := safe i.val valid
      rw [read] at lim
      have orig : good i.val ↔ supported levels marks x l := by unfold good; rw [read]
      simp only [unsigned_abs_correct,bind_ok,lift]
      split
      next diff =>
        apply spec_bind (Vec.index_usize_spec levels _ lim.1)
        intro lev hlev
        have lvl : levels.val[(index (magnitude l)).val]! = lev := by
          rw [getElem!_pos levels.val _ lim.1,hlev]
        split
        next nonzero =>
          apply spec_bind (Vec.index_usize_spec marks _ lim.2)
          intro flag hf
          have seen : marks.val[(index (magnitude l)).val]! = flag := by
            rw [getElem!_pos marks.val _ lim.2,hf]
          split
          next yes =>
            apply spec_mono (advance (orig.mpr (.inr (.inr (seen.trans yes)))))
            intro r hr
            cases r <;> exact hr
          next no =>
            rw [spec_ok]
            refine ⟨by simp,fun all => False.elim ?_⟩
            rcases orig.mp (all i.val valid) with e|e|e
            · exact (bne_iff_ne.mp diff) e
            · exact (bne_iff_ne.mp nonzero) (lvl.symm.trans e)
            · exact no (seen.symm.trans e)
        next root =>
          apply spec_mono (advance ?_)
          · intro r hr
            cases r <;> exact hr
          apply orig.mpr
          exact .inr (.inl (lvl.trans (by by_contra h; exact root (bne_iff_ne.mpr h))))
      next same =>
        apply spec_mono (advance ?_)
        · intro r hr
          cases r <;> exact hr
        apply orig.mpr
        exact .inl (by by_contra h; exact same (bne_iff_ne.mpr h))
    next stop =>
      rw [spec_ok]
      exact ⟨fun _ j hj => state.2.2 j (Nat.zero_le _) (Nat.lt_of_lt_of_le hj (by scalar_tac)),
        fun _ => rfl⟩
  · exact ⟨by simp,by simp,by simp⟩

-- A reference backjump removes exactly the maximal suffix above the
-- requested level, clearing its assignments in reverse trail order.
def undo (levels trail : List Usize) (target : Usize) (vs : List I32) :
    Nat → List I32 × Nat
  | 0 => (vs,0)
  | n+1 =>
    let x := trail[n]!.val
    if levels[x]! ≤ target then (vs,n+1)
    else undo levels trail target (vs.set x 0#i32) n

theorem rollback_exact {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (target : Usize) (safe : ∀ i, i < s.log.val.length →
      s.log.val[i]!.val < s.level.val.length ∧ s.log.val[i]!.val < s.values.val.length) :
    sat.Search.rollback ops s target ⦃ out =>
      out.2 = { s with values := out.2.values, consumed := out.1, depth := target } ∧
      (out.2.values.val,out.1.val) =
        undo s.level.val s.log.val target s.values.val s.log.val.length ⦄ := by
  let ref := undo s.level.val s.log.val target
  let result := ref s.values.val s.log.val.length
  unfold sat.Search.rollback
  apply spec_bind (Pₘ := fun p => (p.1.val,p.2.val) = result)
  rotate_left
  · rintro ⟨_,_⟩ post
    apply (spec_ok ..).mpr
    exact ⟨rfl,post⟩
  unfold sat.Search.rollback_loop
  apply loop.spec_decr_nat (fun p => p.2.val) (fun p =>
    p.2.val ≤ s.log.val.length ∧ p.1.val.length = s.values.val.length ∧
    ref p.1.val p.2.val = result)
  · rintro ⟨v,i⟩ inv
    change i.val ≤ s.log.val.length ∧ v.val.length = s.values.val.length ∧ ref v.val i.val = result at inv
    obtain ⟨bound,len,eq⟩ := inv
    simp only [sat.Search.rollback_loop.body,Vec.index_slice_index,Vec.index_mut_slice_index]
    split
    next pos =>
      have positive : 0 < i.val := by scalar_tac
      apply spec_bind (UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro j hj
      have step : i.val = j.val + 1 := by scalar_tac
      have inLog : j.val < s.log.val.length := by omega
      apply spec_bind (Vec.index_usize_spec s.log j inLog)
      intro x hx
      have read : s.log.val[j.val]! = x := by rw [getElem!_pos s.log.val j.val inLog,hx]
      have limits := safe j.val inLog
      rw [read] at limits
      apply spec_bind (Vec.index_usize_spec s.level x limits.1)
      intro lvl hl
      have readLvl : s.level.val[x.val]! = lvl := by rw [getElem!_pos s.level.val x.val limits.1,hl]
      unfold ref at eq
      simp only [step,undo,read,readLvl] at eq
      split
      next keep =>
        rw [spec_ok]
        change (v.val,i.val) = result
        simpa only [step,ite_eq_left keep] using eq
      next clear =>
        apply spec_bind (Vec.index_mut_usize_spec v x (by rw [show v.length = s.values.val.length from len]; exact limits.2))
        rintro ⟨_,put⟩ hp
        simp only [uncurry'_pair] at hp
        apply (spec_ok ..).mpr
        refine ⟨⟨inLog.le,?_,?_⟩,show j.val < i.val by omega⟩
        · simp [hp.2,len]
        · simp only [hp.2, Vec.set_val_eq,ref]
          simpa only [ite_eq_right clear] using eq
    next zero =>
      have h : i.val = 0 := by scalar_tac
      rw [spec_ok]
      change (v.val,i.val) = result
      rw [h] at eq ⊢
      exact eq
  · exact ⟨Nat.le_refl _,rfl,rfl⟩

theorem select_exact (parent taken hit : Bool) :
    rtl.select_arm parent taken hit ⦃ out =>
      out = (parent && !taken && hit, taken || hit) ⦄ := by
  cases parent <;> cases taken <;> cases hit <;> simp [rtl.select_arm]

def arms (parent taken : Bool) : List Bool → Result (List Bool)
  | [] => ok []
  | x :: xs => do
    let (active, matched) ← rtl.select_arm parent taken x
    let tail ← arms parent matched xs
    ok (active :: tail)

def FirstMatch (parent taken : Bool) (xs : List Bool) (i : Nat) :=
  parent && !taken && !(xs.take i).any id && xs[i]!

theorem arms_exact (parent taken : Bool) (xs : List Bool) :
    arms parent taken xs ⦃ ys =>
      ys.length = xs.length ∧
      ∀ i, i < xs.length → ys[i]! = FirstMatch parent taken xs i ⦄ := by
  induction xs generalizing taken with
  | nil => simp [arms]
  | cons x xs ih =>
    rw [arms]
    apply spec_bind (select_exact parent taken x)
    intro pair eq
    subst pair
    apply spec_bind (ih (taken || x))
    intro ys post
    rw [spec_ok]
    refine ⟨by simp [post.1], ?_⟩
    intro i lt
    cases i with
    | zero => simp [FirstMatch]
    | succ j =>
      have pre := post.2 j (by simpa using lt)
      cases parent <;> cases taken <;> cases x <;>
        simp [FirstMatch] at pre ⊢ <;> exact pre

def escapeValue (n : Nat) : Option Nat :=
  match n with
  | 110 => some 10
  | 116 => some 9
  | 118 => some 11
  | 102 => some 12
  | 97 => some 7
  | 92 => some 92
  | 34 => some 34
  | _ => none

theorem escape_exact (c : U8) :
    elab.escape_byte c ⦃ out => out.map UScalar.val = escapeValue c.val ⦄ := by
  unfold elab.escape_byte
  split <;> rw [spec_ok]
  all_goals try rfl
  have byteEq (u v : U8) : u = v ↔ u.val = v.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp only [byteEq] at *
  simp only [show (110#8#uscalar : U8).val = 110 by rfl,
    show (116#8#uscalar : U8).val = 116 by rfl,
    show (118#8#uscalar : U8).val = 118 by rfl,
    show (102#8#uscalar : U8).val = 102 by rfl,
    show (97#8#uscalar : U8).val = 97 by rfl,
    show (92#8#uscalar : U8).val = 92 by rfl,
    show (34#8#uscalar : U8).val = 34 by rfl] at *
  unfold escapeValue
  split <;> first | rfl | contradiction

def wordByte (c : U8) : Prop :=
  (97#u8 ≤ c ∧ c ≤ 122#u8) ∨ (65#u8 ≤ c ∧ c ≤ 90#u8) ∨
  (48#u8 ≤ c ∧ c ≤ 57#u8) ∨ c = 95#u8 ∨ c = 36#u8

set_option maxHeartbeats 1500000 in
theorem macro_boundary (bs : Slice U8) :
    rtl.macro_word bs ⦃ k =>
      Translation.First 0 bs.val.length (fun j => wordByte bs.val[j]!) k ⦄ := by
  unfold rtl.macro_word rtl.macro_word_loop
  apply Translation.scan_first (0#usize) bs.val.length (fun j => wordByte bs.val[j]!) _ (by simp)
  intro i h
  simp only [rtl.macro_word_loop.body]
  split
  next small =>
    have hi : i.val < bs.val.length := small
    apply spec_bind (Slice.index_usize_spec bs i hi)
    intro x hx
    have eq : bs.val[i.val]! = x := by rw [getElem!_pos bs.val _ hi, hx]
    repeat' split
    all_goals first
      | apply Translation.advance _ _ _ _ h hi bs.property
        simp only [eq,wordByte]
        tauto
      | rw [spec_ok]
        refine ⟨h, fun _ => ?_⟩
        simp only [eq,wordByte]
        tauto
  next no =>
    rw [spec_ok]
    exact ⟨h, fun le => False.elim (no le)⟩

#print axioms scale_all
#print axioms rescale_exact
#print axioms rounded_distance
#print axioms rescale_units
#print axioms underflow_tie
#print axioms record_exact
#print axioms binary_loop
#print axioms binary_exact
#print axioms redundancy_exact
#print axioms rollback_exact
#print axioms select_exact
#print axioms arms_exact
#print axioms escape_exact
#print axioms macro_boundary
end SearchChain
