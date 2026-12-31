import test_cdcl_source

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck CDCLSource
open logicsat
namespace Translation

-- A scan that stops at the first item not satisfying skip, or at the end.
def Prefix (start stop : Nat) (skip : Nat → Prop) (i : Usize) :=
  start ≤ i.val ∧ i.val ≤ stop ∧ ∀ j, start ≤ j → j < i.val → skip j

def First (start stop : Nat) (skip : Nat → Prop) (i : Usize) :=
  Prefix start stop skip i ∧ (i.val < stop → ¬skip i.val)

def Progress (start stop : Nat) (skip : Nat → Prop) (i : Usize) :
    ControlFlow Usize Usize → Prop
  | .done k => First start stop skip k
  | .cont k => Prefix start stop skip k ∧ stop - k.val < stop - i.val

theorem advance (s n : Nat) (p : Nat → Prop) (i : Usize)
    (h : Prefix s n p i) (lt : i.val < n) (bound : n ≤ Usize.max) (hit : p i.val) :
    (do let j ← i + 1#usize; ok (cont j)) ⦃ r => Progress s n p i r ⦄ := by
  apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  intro j hj
  have eq : j.val = i.val + 1 := by simpa using hj
  obtain ⟨lo, _, prior⟩ := h
  rw [spec_ok]
  refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
  intro k a b
  by_cases same : k = i.val
  · exact same.symm ▸ hit
  · exact prior k a (by omega)

theorem scan_first (start : Usize) (stop : Nat) (p : Nat → Prop)
    (body : Usize → Result (ControlFlow Usize Usize)) (bound : start.val ≤ stop)
    (rule : ∀ i, Prefix start.val stop p i →
      body i ⦃ r => Progress start.val stop p i r ⦄) :
    loop body start ⦃ k => First start.val stop p k ⦄ := by
  apply loop.spec_decr_nat (fun i => stop - i.val) (Prefix start.val stop p)
  · intro i h
    apply spec_mono (rule i h)
    intro r hr
    cases r <;> exact hr
  · exact ⟨Nat.le_refl _, bound, by intros; omega⟩

def rejected (row : Slice U32) (assigned : Slice Bool) (i : Nat) : Prop :=
  assigned.val[(opposite (row.val[i]!)).val]! = true

theorem rup_replacement (row : Slice U32) (assigned : Slice Bool)
    (size : 2 ≤ row.val.length)
    (safe : ∀ i, 2 ≤ i → i < row.val.length →
      (opposite (row.val[i]!)).val < assigned.val.length) :
    rup.replacement row assigned ⦃ k => First 2 row.val.length (rejected row assigned) k ⦄ := by
  unfold rup.replacement rup.replacement_loop
  apply scan_first (2#usize) row.val.length (rejected row assigned) _ (by simpa using size)
  intro i h
  simp only [rup.replacement_loop.body, lift, bind_ok]
  split
  next smaller =>
    have hi : i.val < row.val.length := smaller
    apply spec_bind (Slice.index_usize_spec row i hi)
    intro x hx
    have eq : row.val[i.val]! = x := by simp [hi, hx]
    have valid := safe i.val (by simpa using h.1) hi
    rw [eq] at valid
    apply spec_bind (Slice.index_usize_spec assigned (opposite x) valid)
    intro b hb
    have test : rejected row assigned i.val ↔ b = true := by
      unfold rejected
      rw [eq]
      rw [getElem!_pos assigned.val (opposite x).val valid, hb]
    cases b
    · simp only [Bool.false_eq_true, ite_false, spec_ok]
      exact ⟨h, fun _ => mt test.mp (by decide)⟩
    · simp only [ite_true]
      exact advance _ _ _ i h hi row.property (test.mpr rfl)
  next no =>
    rw [spec_ok]
    exact ⟨h, fun hlt => False.elim (no hlt)⟩

def falsified (row assigned : Slice I32) (i : Nat) : Prop :=
  assigned.val[(index (magnitude row.val[i]!)).val]!.val = -row.val[i]!.val

theorem sat_replacement (row assigned : Slice I32)
    (size : 2 ≤ row.val.length)
    (safe : ∀ i, 2 ≤ i → i < row.val.length →
      (index (magnitude row.val[i]!)).val < assigned.val.length ∧
      row.val[i]!.val ≠ IScalar.min .I32) :
    sat.replacement row assigned ⦃ k => First 2 row.val.length (falsified row assigned) k ⦄ := by
  unfold sat.replacement sat.replacement_loop
  apply scan_first (2#usize) row.val.length (falsified row assigned) _ (by simpa using size)
  intro i h
  simp only [sat.replacement_loop.body, lift, unsigned_abs_correct, bind_ok]
  split
  next smaller =>
    have hi : i.val < row.val.length := smaller
    apply spec_bind (Slice.index_usize_spec row i hi)
    intro x hx
    have eq : row.val[i.val]! = x := by simp [hi, hx]
    have valid := safe i.val (by simpa using h.1) hi
    rw [eq] at valid
    apply spec_bind (Slice.index_usize_spec assigned (index (magnitude x)) valid.1)
    intro v hv
    apply spec_bind (IScalar.neg_step x valid.2)
    intro z hz
    have test : falsified row assigned i.val ↔ v = z := by
      unfold falsified
      rw [eq]
      have vEq : assigned.val[(index (magnitude x)).val]! = v := by rw [getElem!_pos assigned.val (index (magnitude x)).val valid.1, hv]
      rw [vEq]
      exact ⟨fun a => by scalar_tac, fun e => by rw [e]; exact hz⟩
    split
    next yes => exact advance _ _ _ i h hi row.property (test.mpr yes)
    next no =>
      rw [spec_ok]
      exact ⟨h, fun _ => mt test.mp no⟩
  next no =>
    rw [spec_ok]
    exact ⟨h, fun hlt => False.elim (no hlt)⟩

-- A reverse walk has a witness in the initial prefix. It keeps one in
-- the shrinking prefix and skips only unmarked entries.
def marked (log : Slice Usize) (seen : Slice Bool) (i : Nat) : Prop :=
  seen.val[log.val[i]!.val]! = true

theorem pivot_latest (log : Slice Usize) (seen : Slice Bool) (cursor : Usize)
    (fits : cursor.val ≤ log.val.length)
    (valid : ∀ i, i < cursor.val → log.val[i]!.val < seen.val.length)
    (ready : ∃ i < cursor.val, marked log seen i) :
    sat.pivot_position log seen cursor ⦃ k =>
      k.val < cursor.val ∧ marked log seen k.val ∧
      ∀ j, k.val < j → j < cursor.val → ¬marked log seen j ⦄ := by
  have one : (1#usize).val = 1 := by simp
  have pos : 0 < cursor.val := by obtain ⟨_, h, _⟩ := ready; omega
  unfold sat.pivot_position
  apply spec_bind (UScalar.sub_spec (x := cursor) (y := 1#usize) (by omega))
  intro k hk
  unfold sat.pivot_position_loop
  apply loop.spec_decr_nat (fun i => i.val) (fun i =>
    i.val < cursor.val ∧ (∃ j ≤ i.val, marked log seen j) ∧
      ∀ j, i.val < j → j < cursor.val → ¬marked log seen j)
  · intro i state
    obtain ⟨lt, ⟨j,hj,found⟩, later⟩ := state
    have inLog := Nat.lt_of_lt_of_le lt fits
    unfold sat.pivot_position_loop.body
    apply spec_bind (Slice.index_usize_spec log i inLog)
    intro x hx
    have eq : log.val[i.val]! = x := by rw [getElem!_pos log.val i.val inLog, hx]
    have bound := valid i.val lt
    rw [eq] at bound
    apply spec_bind (Slice.index_usize_spec seen x bound)
    intro b hb
    have test : marked log seen i.val ↔ b = true := by
      unfold marked
      rw [eq, getElem!_pos seen.val x.val bound, hb]
    cases b
    · have different : j ≠ i.val := fun h => by
        have := test.mp (h ▸ found)
        contradiction
      simp only [Bool.false_eq_true, ite_false]
      apply spec_bind (UScalar.sub_spec (x := i) (y := 1#usize) (by omega))
      intro prev hp
      rw [spec_ok]
      refine ⟨⟨by omega, ⟨j, by omega, found⟩, ?_⟩, by omega⟩
      intro t before stop
      by_cases same : t = i.val
      · subst t
        exact mt test.mp (by decide)
      · exact later t (by omega) stop
    · simp only [ite_true, spec_ok]
      exact ⟨lt, test.mpr rfl, later⟩
  · obtain ⟨j,hj,found⟩ := ready
    exact ⟨by omega, ⟨j,by omega,found⟩, by intros; omega⟩

-- All logical outputs are independent of the activity array and bump.
-- The returned Boolean is the exact trigger of the unchanged f64 update.
theorem visit_exact (s : Slice Bool) (r : alloc.vec.Vec I32)
    (n x pivot level depth : Usize) (lit : I32) (hx : x.val < s.length)
    (countRoom : n.val < Usize.max) (rowRoom : r.val.length < Usize.max) :
    sat.visit_cut s r n x pivot level depth lit ⦃ out =>
      out.1 = (marker s x pivot level hx).1 ∧
      out.2.1 = (marker s x pivot level hx).2 ∧
      out.2.2.1.val = (if out.1 && level != depth then r.val ++ [lit] else r.val) ∧
      out.2.2.2.val = n.val + (if out.1 && level == depth then 1 else 0) ⦄ := by
  unfold sat.visit_cut
  apply spec_bind (mark_exact s x pivot level hx)
  rintro ⟨flag, seen⟩ he
  rw [← he]
  cases flag
  · simp
  · simp only
    split
    next same =>
      apply spec_bind (UScalar.add_spec (x := n) (y := 1#usize) (by scalar_tac))
      intro j hj
      simp [same,hj]
    next diff =>
      apply spec_bind (alloc.vec.Vec.push_spec r lit rowRoom)
      intro row hrow
      simp [diff,hrow]

-- After the allocation has grown, the source is wholly in the old region.
-- The copied prefix cannot overwrite either the source or the appended item.
theorem copy_exact {T : Type} (copy : core.marker.Copy T) (data : Slice T)
    (base start len : Usize) (fromOld : start.val + len.val ≤ base.val)
    (room : base.val + len.val ≤ data.val.length) :
    sat.copy_span copy data base start len ⦃ out =>
      out.val = data.val.take base.val ++
        (data.val.take base.val).slice start.val (start.val + len.val) ++
        data.val.drop (base.val + len.val) ∧ out.length = data.length ⦄ := by
  have b : base.val ≤ data.val.length := by omega
  unfold sat.copy_span
  apply spec_bind (core.slice.Slice.split_at_mut.spec data base b)
  rintro ⟨⟨old,new⟩,merge⟩ h
  simp only [uncurry'_pair] at h
  obtain ⟨lo, ln, oldEq, newEq, join⟩ := h
  have enough : len.val ≤ new.length := by
    change base.val + len.val ≤ data.length at room
    omega
  apply spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    ⟨len⟩ new enough)
  rintro ⟨dst,put⟩ d
  simp only [uncurry'_pair] at d
  obtain ⟨_, dl, putEq⟩ := d
  apply spec_bind (UScalar.add_spec (x := start) (y := len) (by scalar_tac))
  intro stop stopEq
  have valid : start.val ≤ stop.val := by omega
  have fits : stop.val ≤ old.length := by omega
  apply spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨start,stop⟩ old valid fits)
  intro src sr
  obtain ⟨srcEq, sl⟩ := sr
  change src.length = stop.val - start.val at sl
  change src.val = old.val.slice start.val stop.val at srcEq
  have same : dst.length = src.length := by omega
  apply spec_bind (core.slice.Slice.copy_from_slice.step_spec copy dst src same)
  intro replacement hcopy
  subst replacement
  have putLen : (put src).length = data.length - base.val := by
    rw [← ln]
    change (put src).val.length = new.val.length
    rw [putEq, List.length_setSlice!]
  have actual := join old (put src) lo putLen
  rw [spec_ok]
  refine ⟨?_, actual.2⟩
  have srcLen : src.val.length = len.val := by
    change src.length = len.val
    omega
  have fit : len.val ≤ new.val.length := enough
  rw [actual.1, oldEq, putEq]
  simp only [List.setSlice!, srcLen, Nat.sub_zero,
      Nat.min_eq_left fit, Nat.zero_add, List.take_zero, List.nil_append,
      show src.val.take len.val = src.val by rw [← srcLen, List.take_length],
      List.append_assoc]
  rw [srcEq, stopEq, oldEq, newEq, List.drop_drop]

-- ASCII boundary of an escaped name, including form feed and CR.
def blank (c : U8) := c = 32#u8 ∨ c = 9#u8 ∨ c = 10#u8 ∨ c = 13#u8 ∨ c = 12#u8

theorem identifier (bs : Slice U8) (nonempty : 1 ≤ bs.val.length) :
    rtl.identifier_end bs ⦃ k => First 1 bs.val.length (fun j => ¬blank bs.val[j]!) k ⦄ := by
  unfold rtl.identifier_end rtl.identifier_end_loop
  apply scan_first (1#usize) bs.val.length (fun j => ¬blank bs.val[j]!) _ (by simpa using nonempty)
  intro i h
  simp only [rtl.identifier_end_loop.body]
  split
  next small =>
    have hi : i.val < bs.val.length := small
    apply spec_bind (Slice.index_usize_spec bs i hi)
    intro x hx
    have eq : bs.val[i.val]! = x := by rw [getElem!_pos bs.val _ hi, hx]
    split
    all_goals simp only [bind_ok, Bool.false_eq_true, ite_true, ite_false]
    all_goals first
      | rw [spec_ok]; exact ⟨h, fun _ hn => hn (by rw [eq]; unfold blank; grind)⟩
      | apply advance _ _ _ _ h hi bs.property; rw [eq]; unfold blank; grind

  next no =>
    rw [spec_ok]
    exact ⟨h, fun le => False.elim (no le)⟩

-- i is a byte position, with slot zero reserved for the opening quote.
-- A protected byte can never close the token, even when it is a quote.
inductive Scanned (bs : Slice U8) : Nat → Bool → Prop where
  | start : Scanned bs 1 false
  | escaped {i} (prev : Scanned bs i true) (bound : i < bs.val.length) :
      Scanned bs (i+1) false
  | normal {i} (prev : Scanned bs i false) (bound : i < bs.val.length)
      (openToken : bs.val[i]! ≠ 34#u8) :
      Scanned bs (i+1) (decide (bs.val[i]! = 92#u8))

def validScan (bs : Slice U8) (st : Usize × Bool) :=
  st.1.val ≤ bs.val.length ∧ Scanned bs st.1.val st.2

def closing (bs : Slice U8) (i : Usize) :=
  (i.val = bs.val.length ∧ ∃ e, Scanned bs i.val e) ∨
  (i.val < bs.val.length ∧ Scanned bs i.val false ∧ bs.val[i.val]! = 34#u8)

theorem byte_advance (bs : Slice U8) (i : Usize) (esc : Bool)
    (lt : i.val < bs.val.length) (next : Scanned bs (i.val+1) esc) :
    (do let j ← i + 1#usize; ok (cont (j,esc))) ⦃ r =>
      match r with
      | .done j => closing bs j
      | .cont st => validScan bs st ∧ bs.val.length - st.1.val < bs.val.length - i.val ⦄ := by
  apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  intro j hj
  have eq : j.val = i.val + 1 := by simpa using hj
  rw [spec_ok]
  simp only [validScan, eq]
  exact ⟨⟨by omega, next⟩,by omega⟩

theorem scan_quoted (bs : Slice U8) (nonempty : 1 ≤ bs.val.length) :
    rtl.quote_end bs ⦃ i => closing bs i ⦄ := by
  unfold rtl.quote_end rtl.quote_end_loop
  apply loop.spec_decr_nat (fun st => bs.val.length - st.1.val) (validScan bs)
  · rintro ⟨i,e⟩ ⟨bound, prev⟩
    change i.val ≤ bs.val.length at bound
    change Scanned bs i.val e at prev
    simp only [rtl.quote_end_loop.body]
    split
    next small =>
      have hi : i.val < bs.val.length := small
      cases e
      · simp only [Bool.false_eq_true, ite_false]
        apply spec_bind (Slice.index_usize_spec bs i hi)
        intro x hx
        have val : bs.val[i.val]! = x := by rw [getElem!_pos bs.val i.val hi,hx]
        split
        next keep =>
          have ne : bs.val[i.val]! ≠ 34#u8 := by simpa only [val, bne_iff_ne] using keep
          have next := Scanned.normal prev hi ne
          rw [val] at next
          by_cases hit : x = 92#u8
          · simp only [hit, ite_true, bind_ok, decide_true] at next ⊢
            apply spec_mono (byte_advance _ i _ hi next)
            intro r hr
            cases r <;> exact hr
          · simp only [hit, ite_false, bind_ok, decide_false] at next ⊢
            apply spec_mono (byte_advance _ i _ hi next)
            intro r hr
            cases r <;> exact hr
        next stop =>
          rw [spec_ok]
          exact Or.inr ⟨hi,prev,by rw [val]; by_contra neq; exact stop (bne_iff_ne.mpr neq)⟩
      · simp only [ite_true, bind_ok]
        apply spec_mono (byte_advance _ i _ hi (Scanned.escaped prev hi))
        intro r hr
        cases r <;> exact hr
    next done =>
      rw [spec_ok]
      have ge : ¬ i.val < bs.val.length := done
      exact Or.inl ⟨by omega, e, prev⟩
  · exact ⟨by simpa using nonempty, Scanned.start⟩

-- This definition only uses the input, independently of the loop state.
def escapeAt (bs : Slice U8) : Nat → Bool
  | 0 => false
  | n+1 => if n = 0 then false else !escapeAt bs n && decide (bs.val[n]! = 92#u8)

def closesAt (bs : Slice U8) (i : Nat) : Prop :=
  escapeAt bs i = false ∧ bs.val[i]! = 34#u8

theorem reachable_prefix {bs : Slice U8} {i : Nat} {esc : Bool} (state : Scanned bs i esc) :
    1 ≤ i ∧ escapeAt bs i = esc ∧ ∀ j, 1 ≤ j → j < i → ¬closesAt bs j := by
  induction state with
  | start => exact ⟨Nat.le_refl _, rfl, by intros; omega⟩
  | @escaped i _ _ ih =>
    obtain ⟨pos, flag, earlier⟩ := ih
    refine ⟨by omega, ?_, ?_⟩
    · simp [escapeAt, flag, Nat.ne_of_gt pos]
    · intro j lo hi
      by_cases atI : j = i
      · subst j; simp [closesAt, flag]
      · exact earlier _ lo (by omega)
  | @normal i _ _ ne ih =>
    obtain ⟨pos, flag, earlier⟩ := ih
    refine ⟨by omega, ?_, ?_⟩
    · simp [escapeAt, flag, Nat.ne_of_gt pos]
    · intro j lo hi
      by_cases atI : j = i
      · subst j; exact fun pair => ne pair.2
      · exact earlier _ lo (by omega)

theorem first_closing_quote (bs : Slice U8) (nonempty : 1 ≤ bs.val.length) :
    rtl.quote_end bs ⦃ k => First 1 bs.val.length (fun j => ¬closesAt bs j) k ⦄ := by
  apply spec_mono (scan_quoted bs nonempty)
  intro k post
  rcases post with ⟨endPos,esc,path⟩ | ⟨lt,path,c⟩
  · obtain ⟨pos,_,prior⟩ := reachable_prefix path
    exact ⟨⟨pos,Nat.le_of_eq endPos,prior⟩, by intros; omega⟩
  · obtain ⟨pos,flag,prior⟩ := reachable_prefix path
    exact ⟨⟨pos,Nat.le_of_lt lt,prior⟩,fun _ missing => missing ⟨flag,c⟩⟩

-- One visit produces the same activity event for arbitrary
-- initial scores. This is equality of ordered events, not a real-number
-- approximation to IEEE floating point.
def applyEvents {α : Type} (update : α → Usize → α) (v : α) (events : List Usize) : α :=
  events.foldl update v

theorem visit_event {α : Type} (update : α → Usize → α) (state : α)
    (s : Slice Bool) (r : alloc.vec.Vec I32)
    (n x pivot level depth : Usize) (lit : I32) (hx : x.val < s.length)
    (countRoom : n.val < Usize.max) (rowRoom : r.val.length < Usize.max) :
    sat.visit_cut s r n x pivot level depth lit ⦃ out =>
      applyEvents update state (if out.1 then [x] else []) =
        (if (marker s x pivot level hx).1 then update state x else state) ⦄ := by
  apply spec_mono (visit_exact s r n x pivot level depth lit hx countRoom rowRoom)
  intro out result
  rw [result.1]
  split <;> rfl

-- Return the length consumed from the body of a line or block comment,
-- after the two-byte opener. A missing block terminator is rejected.
def lineSkip (bs : Slice U8) (j : Nat) : Prop := bs.val[j]! ≠ 10#u8

def blockSkip (bs : Slice U8) (j : Nat) : Prop :=
  bs.val[j-1]! ≠ 42#u8 ∨ bs.val[j]! ≠ 47#u8

theorem line_boundary (bs : Slice U8) :
    rtl.comment_len_loop1 bs 0#usize ⦃ k => First 0 bs.val.length (lineSkip bs) k ⦄ := by
  unfold rtl.comment_len_loop1
  apply scan_first (0#usize) bs.val.length (lineSkip bs) _ (by simp)
  intro i h
  simp only [rtl.comment_len_loop1.body]
  split
  next inside =>
    have hi : i.val < bs.val.length := inside
    apply spec_bind (Slice.index_usize_spec bs i hi)
    intro x hx
    have same : lineSkip bs i.val ↔ x ≠ 10#u8 := by
      unfold lineSkip
      rw [getElem!_pos bs.val i.val hi, hx]
    split
    next more => exact advance _ _ _ i h hi bs.property (same.mpr (bne_iff_ne.mp more))
    next stop =>
      rw [spec_ok]
      exact ⟨h, fun _ miss => stop (bne_iff_ne.mpr (same.mp miss))⟩
  next done =>
    rw [spec_ok]
    exact ⟨h, fun le => False.elim (done le)⟩

theorem block_boundary (bs : Slice U8) :
    rtl.comment_len_loop0 bs 1#usize ⦃ k =>
      First 1 (max 1 bs.val.length) (blockSkip bs) k ⦄ := by
  unfold rtl.comment_len_loop0
  apply scan_first (1#usize) (max 1 bs.val.length) (blockSkip bs) _ (by simp)
  intro i h
  have lower : 1 ≤ i.val := by simpa using h.1
  simp only [rtl.comment_len_loop0.body]
  split
  next inside =>
    have hi : i.val < bs.val.length := inside
    have lt : i.val < max 1 bs.val.length := by omega
    have fits : max 1 bs.val.length ≤ Usize.max := by have := bs.property; omega
    have one : (1#usize).val = 1 := by simp
    apply spec_bind (UScalar.sub_spec (x := i) (y := 1#usize) (by omega))
    intro j hj
    have eq : j.val = i.val-1 := by simpa using hj.1
    have hjb : j.val < bs.val.length := by omega
    apply spec_bind (Slice.index_usize_spec bs j hjb)
    intro x hx
    have prev : bs.val[i.val-1]! = x := by rw [← eq, getElem!_pos bs.val j.val hjb, hx]
    split
    next notStar =>
      apply advance _ _ _ i h lt fits
      exact Or.inl (by rw [prev]; exact bne_iff_ne.mp notStar)
    next star =>
      apply spec_bind (Slice.index_usize_spec bs i hi)
      intro y hy
      have cur : bs.val[i.val]! = y := by rw [getElem!_pos bs.val i.val hi, hy]
      split
      next notSlash =>
        apply advance _ _ _ i h lt fits
        exact Or.inr (by rw [cur]; exact bne_iff_ne.mp notSlash)
      next slash =>
        rw [spec_ok]
        refine ⟨h, ?_⟩
        intro _ miss
        unfold blockSkip at miss
        rw [prev, cur] at miss
        exact miss.elim (fun ne => star (bne_iff_ne.mpr ne))
          (fun ne => slash (bne_iff_ne.mpr ne))
  next done =>
    rw [spec_ok]
    have ge : ¬i.val < bs.val.length := done
    exact ⟨h,by intros; omega⟩

def commentResult (bs : Slice U8) (block : Bool) (result : Option Usize) :=
  ∃ k, (if block then First 1 (max 1 bs.val.length) (blockSkip bs) k
                 else First 0 bs.val.length (lineSkip bs) k) ∧
    (if k.val < bs.val.length then ∃ n, result = some n ∧ n.val = k.val + 1
     else result = if block then none else some k)

theorem comment_exact (bs : Slice U8) (block : Bool) :
    rtl.comment_len bs block ⦃ result => commentResult bs block result ⦄ := by
  cases block
  · simp only [rtl.comment_len, Bool.false_eq_true, ite_false]
    apply spec_bind (line_boundary bs)
    intro k hk
    split
    next lt =>
      have inside : k.val < bs.val.length := lt
      apply spec_bind (UScalar.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      intro n hn
      rw [spec_ok]
      exact ⟨k,hk,by rw [ite_eq_left inside]; exact ⟨n,rfl,by simpa using hn⟩⟩
    next ge =>
      have outside : ¬k.val < bs.val.length := ge
      rw [spec_ok]
      exact ⟨k,hk,by rw [ite_eq_right outside]; rfl⟩
  · simp only [rtl.comment_len, ite_true]
    apply spec_bind (block_boundary bs)
    intro k hk
    split
    next lt =>
      have inside : k.val < bs.val.length := lt
      apply spec_bind (UScalar.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      intro n hn
      rw [spec_ok]
      exact ⟨k,hk,by rw [ite_eq_left inside]; exact ⟨n,rfl,by simpa using hn⟩⟩
    next ge =>
      have outside : ¬k.val < bs.val.length := ge
      rw [spec_ok]
      exact ⟨k,hk,by rw [ite_eq_right outside]; rfl⟩

-- An unmatched opening quote yields none, whereas a name running to EOF
-- consumes all its bytes. No lifetime or string-pattern axiom is needed.
def tokenResult (bs : Slice U8) (result : Option Usize) : Prop :=
  if bs.val.length = 0 then result = none
  else if bs.val[0]! = 92#u8 then
    ∃ k, result = some k ∧ First 1 bs.val.length (fun j => ¬blank bs.val[j]!) k
  else if bs.val[0]! = 34#u8 then
    ∃ k, First 1 bs.val.length (fun j => ¬closesAt bs j) k ∧
      (if k.val = bs.val.length then result = none
       else ∃ n, result = some n ∧ n.val = k.val+1)
  else result = none

theorem protected_exact (bs : Slice U8) :
    rtl.protected_len bs ⦃ result => tokenResult bs result ⦄ := by
  unfold rtl.protected_len
  apply spec_bind (core.slice.Slice.is_empty_spec bs)
  intro b hb
  by_cases empty : bs.val.length = 0
  · have h : b = true := by rw [hb]; exact empty
    simp only [h, ite_true, spec_ok, tokenResult, empty]
  · have h : b = false := Bool.eq_false_iff.mpr (fun eq => empty (hb.mp eq))
    simp only [h, Bool.false_eq_true, ite_false]
    have pos : 1 ≤ bs.val.length := by omega
    have hi : (0#usize).val < bs.val.length := by simp; omega
    apply spec_bind (Slice.index_usize_spec bs 0#usize hi)
    intro c hc
    have first : bs.val[0]! = c := by
      rw [getElem!_pos bs.val 0 (by omega)]
      simpa using hc.symm
    split
    next slash =>
      apply spec_bind (identifier bs pos)
      intro k hk
      rw [spec_ok]
      unfold tokenResult
      rw [ite_eq_right empty, first, ite_eq_left slash]
      exact ⟨k,rfl,hk⟩
    next normal =>
      split
      next bad =>
        rw [spec_ok]
        unfold tokenResult
        rw [ite_eq_right empty, first, ite_eq_right normal, ite_eq_right (bne_iff_ne.mp bad)]
      next quoted =>
        have quote : c = 34#u8 := by by_contra ne; exact quoted (bne_iff_ne.mpr ne)
        apply spec_bind (first_closing_quote bs pos)
        intro k hk
        split
        next last =>
          have eq : k.val = bs.val.length := by rw [last]; rfl
          rw [spec_ok]
          unfold tokenResult
          rw [ite_eq_right empty, first, ite_eq_right normal, ite_eq_left quote]
          exact ⟨k,hk,by rw [ite_eq_left eq]⟩
        next before =>
          have le := hk.1.2.1
          have ne : k.val ≠ bs.val.length := by
            intro eq
            apply before
            exact UScalar.eq_of_val_eq eq
          have lt : k.val < bs.val.length := by omega
          apply spec_bind (UScalar.add_spec (x := k) (y := 1#usize) (by scalar_tac))
          intro n hn
          rw [spec_ok]
          unfold tokenResult
          rw [ite_eq_right empty, first, ite_eq_right normal, ite_eq_left quote]
          exact ⟨k,hk,by rw [ite_eq_right ne]; exact ⟨n,rfl,by simpa using hn⟩⟩

-- In each clause visit the score update occurs on the Boolean returned by
-- the production cut transition. Neither the score nor its precision is a
-- hypothesis of the logical proof. List order and repeated indices matter.
structure Event where
  x : Usize
  pivot : Usize
  level : Usize
  depth : Usize
  lit : I32

def eventMask (s : Slice Bool) (e : Event) : Bool :=
  decide (e.x ≠ e.pivot ∧ e.level ≠ 0#usize ∧ s.val[e.x.val]! = false)

def markedAfter (s : Slice Bool) (e : Event) : Slice Bool :=
  if eventMask s e then s.set e.x true else s

-- A pivot discharges one current-level mark between successive reason rows.
inductive CutStep where
  | visit (e : Event)
  | clear (x : Usize)

def stepIndex : CutStep → Usize
  | .visit e => e.x
  | .clear x => x

def balance (s : Slice Bool) (n : Nat) : List CutStep → Prop
  | [] => True
  | .clear x :: es => n > 0 ∧ balance (s.set x false) (n-1) es
  | .visit e :: es => balance (markedAfter s e)
      (n + if eventMask s e && e.level == e.depth then 1 else 0) es

def referenceEvents (s : Slice Bool) : List CutStep → List Usize
  | [] => []
  | .clear x :: es => referenceEvents (s.set x false) es
  | .visit e :: es =>
    let tail := referenceEvents (markedAfter s e) es
    if eventMask s e then e.x :: tail else tail

def runEvents {α : Type} (update : α → Usize → α) (v : α) (s : Slice Bool)
    (r : alloc.vec.Vec I32) (n : Usize) : List CutStep → Result α
  | [] => ok v
  | .clear x :: es => do
    let s' ← s.update x false
    let n' ← n - 1#usize
    runEvents update v s' r n' es
  | .visit e :: es => do
    let (flag,s',r',n') ← sat.visit_cut s r n e.x e.pivot e.level e.depth e.lit
    runEvents update (if flag then update v e.x else v) s' r' n' es

theorem event_marker (s : Slice Bool) (e : Event) (valid : e.x.val < s.length) :
    marker s e.x e.pivot e.level valid = (eventMask s e, markedAfter s e) := by
  unfold marker markedAfter eventMask
  rw [getElem!_pos s.val e.x.val valid]
  by_cases pivot : e.x = e.pivot
  · simp [pivot]
  by_cases zero : e.level = 0#usize
  · simp [zero]
  cases s.val[e.x.val]'valid <;> simp [pivot,zero]

theorem activity_order {α : Type} (update : α → Usize → α) (v : α) (s : Slice Bool)
    (r : alloc.vec.Vec I32) (n : Usize) (es : List CutStep)
    (safe : ∀ e ∈ es, (stepIndex e).val < s.length)
    (live : balance s n.val es)
    (countSpace : n.val + es.length ≤ Usize.max)
    (rowSpace : r.val.length + es.length ≤ Usize.max) :
    runEvents update v s r n es ⦃ result =>
      result = applyEvents update v (referenceEvents s es) ⦄ := by
  induction es generalizing s r n v with
  | nil => simp [runEvents,referenceEvents,applyEvents]
  | cons e es ih =>
    rw [List.length_cons] at countSpace rowSpace
    have bound := safe e (List.mem_cons_self ..)
    have rest := fun d (h : d ∈ es) => safe d (List.mem_cons_of_mem e h)
    cases e with
    | clear x =>
      obtain ⟨nonzero,tail⟩ := live
      rw [runEvents]
      apply spec_bind (Slice.update_spec s x false bound)
      intro s' hs
      subst s'
      apply spec_bind (UScalar.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
      intro prev hp
      simp only [show (1#usize).val = 1 by rfl] at hp
      rw [referenceEvents]
      exact ih v (s.set x false) r prev (by simpa using rest) (hp.1.symm ▸ tail)
        (by omega) (by omega)
    | visit e =>
      rw [runEvents]
      apply spec_bind (visit_exact s r n e.x e.pivot e.level e.depth e.lit bound
        (by omega) (by omega))
      rintro ⟨flag,s',r',n'⟩ post
      rw [event_marker s e bound] at post
      obtain ⟨hf,hs,hr,hn⟩ := post
      change flag = eventMask s e at hf
      change s' = markedAfter s e at hs
      subst flag
      subst s'
      have len : (markedAfter s e).length = s.length := by
        unfold markedAfter
        split <;> simp
      have rn : r'.val.length ≤ r.val.length + 1 := by
        rw [show r'.val = _ from hr]
        split <;> simp
      have cn : n'.val ≤ n.val + 1 := by
        rw [show n'.val = _ from hn]
        split <;> omega
      have tailValid : ∀ d ∈ es, (stepIndex d).val < (markedAfter s e).length := by
        rw [len]
        exact rest
      apply spec_mono (ih (if eventMask s e then update v e.x else v) (markedAfter s e)
        r' n' tailValid (by rw [show n'.val = _ from hn]; exact live) (by omega) (by omega))
      intro out h
      rw [h]
      cases flag : eventMask s e <;> simp [referenceEvents,flag,applyEvents]

-- No count precondition is needed for a sequence containing only visits.
theorem visits_balanced (s : Slice Bool) (n : Nat) (es : List Event) :
    balance s n (es.map CutStep.visit) := by
  induction es generalizing s n with
  | nil => trivial
  | cons e es ih => exact ih _ _

open alloc.vec
def grow (s : sat.Span) := max (s.capacity.val * 2) 2

def CanPush (s : sat.Span) (size : Nat) : Prop :=
  s.len.val ≤ s.capacity.val ∧ s.start.val + s.capacity.val ≤ size ∧
  (s.len = s.capacity → s.capacity.val * 2 ≤ U32.max ∧ size + grow s ≤ Usize.max)

def Pushed {T : Type} (a : sat.WatchLists T) (id : Usize)
    (s : sat.Span) (item : T) (out : sat.WatchLists T) : Prop :=
  ∃ t : sat.Span, out.spans.val = a.spans.val.set id.val t ∧ t.len.val = s.len.val + 1 ∧
  if s.len = s.capacity then
    t.start.val = a.data.val.length ∧ t.capacity.val = grow s ∧
    out.data.val = a.data.val ++ a.data.val.slice s.start.val (s.start.val+s.len.val) ++
      List.replicate (grow s - s.len.val) item
  else
    t.start = s.start ∧ t.capacity = s.capacity ∧
    out.data.val = a.data.val.set (s.start.val + s.len.val) item

theorem push_exact {T : Type} (copy : core.marker.Copy T)
    (a : sat.WatchLists T) (id : Usize) (s : sat.Span) (item : T)
    (valid : id.val < a.spans.val.length) (entry : a.spans.val[id.val] = s)
    (space : CanPush s a.data.val.length)
    (clone : copy.cloneInst.clone item = ok item) :
    sat.WatchLists.push copy a id item ⦃ Pushed a id s item ⦄ := by
  obtain ⟨cap, fits, room⟩ := space
  have addOne : s.len.val + (1#u32).val ≤ U32.max := by
    by_cases full : s.len = s.capacity
    · have bound := (room full).1
      rw [full]
      scalar_tac
    · have diff : s.len.val ≠ s.capacity.val := mt UScalar.eq_of_val_eq full
      scalar_tac
  simp only [sat.WatchLists.push, Vec.index_mut_slice_index, lift, bind_ok]
  apply spec_bind (Vec.index_mut_usize_spec a.spans id valid)
  rintro ⟨z,put⟩ eq
  simp only [uncurry'_pair, entry] at eq
  obtain ⟨hz,hp⟩ := eq
  subst z put
  apply spec_bind (Pₘ := fun result =>
    result.1.val = (if s.len = s.capacity then
        a.data.val ++ a.data.val.slice s.start.val (s.start.val + s.len.val) ++
          List.replicate (grow s - s.len.val) item
      else a.data.val.set (s.start.val + s.len.val) item) ∧
    result.2.1 = (if s.len = s.capacity then a.data.len else s.start) ∧
    result.2.2.val = (if s.len = s.capacity then grow s else s.capacity.val))
  rotate_left
  · rintro ⟨v,i,c⟩ hv
    apply spec_bind (UScalar.add_spec (x := s.len) (y := 1#u32) (by scalar_tac))
    intro len new
    rw [spec_ok]
    refine ⟨⟨i,len,c⟩,Vec.set_val_eq ..,new,?_⟩
    obtain ⟨hdata,hstart,hcap⟩ := hv
    by_cases full : s.len = s.capacity
    · simp only [ite_eq_left full] at hdata hstart hcap ⊢
      exact ⟨congrArg UScalar.val hstart, hcap, hdata⟩
    · simp only [ite_eq_right full] at hdata hstart hcap ⊢
      exact ⟨hstart, UScalar.eq_of_val_eq hcap, hdata⟩
  by_cases full : s.len = s.capacity
  · obtain ⟨dbl,limit⟩ := room full
    have bound : s.capacity.val * (2#u32).val < 2 ^ UScalarTy.U32.numBits := by
      change s.capacity.val * 2 < 4294967296
      scalar_tac
    let d := U32.ofNatCore _ bound
    have he : d.val = s.capacity.val * 2 := by simp [d]
    have succ : s.capacity.checked_mul 2#u32 = some d := by
      unfold U32.checked_mul core.num.checked_mul_UScalar UScalar.mul UScalar.tryMk UScalar.tryMkOpt
      rw [dite_eq_left (show UScalar.check_bounds .U32 _ = true from decide_eq_true bound)]
      rfl
    have size : (UScalar.cast .Usize (core.cmp.impls.OrdU32.max d 2#u32)).val = grow s := by
      rw [U32.cast_Usize_val_eq]
      unfold core.cmp.impls.OrdU32.max grow
      split <;> scalar_tac
    simp only [ite_eq_left full, succ, core.option.Option.expect, ofOption, bind_ok]
    let c := core.cmp.impls.OrdU32.max d 2#u32
    have val : c.val = grow s := by rw [U32.cast_Usize_val_eq] at size; exact size
    apply spec_bind (UScalar.add_spec (x := a.data.len) (y := UScalar.cast .Usize c) (by scalar_tac))
    intro total ht
    rw [U32.cast_Usize_val_eq,val] at ht
    change total.val = a.data.val.length + grow s at ht
    apply spec_bind (Vec.resize_spec copy.cloneInst a.data total item clone)
    intro v hv
    have len : v.slice.val.length = a.data.val.length + grow s := by
      change v.val.length = _
      rw [hv, List.resize_length,ht]
    have extra : s.len.val < grow s := by unfold grow; omega
    apply spec_bind (copy_exact copy v.slice a.data.len s.start (UScalar.cast .Usize s.len)
      (by rw [U32.cast_Usize_val_eq]; exact Nat.le_trans (Nat.add_le_add_left cap _) fits)
      (by rw [U32.cast_Usize_val_eq,len]; change a.data.val.length + _ ≤ _; omega))
    intro changed copyPost
    rw [spec_ok]
    refine ⟨?_,rfl,val⟩
    change changed.val = _
    change v.slice.val = _ at hv
    rw [copyPost.1,U32.cast_Usize_val_eq,hv,ht]
    simp [List.resize, List.drop_append, List.drop_replicate,
      List.take_of_length_le (Nat.le_add_right a.data.val.length (grow s))]
  · simp only [ite_eq_right full]
    apply spec_bind (UScalar.add_spec (x := s.start) (y := UScalar.cast .Usize s.len) (by scalar_tac))
    intro i hi
    rw [U32.cast_Usize_val_eq] at hi
    have diff : s.len.val ≠ s.capacity.val := mt UScalar.eq_of_val_eq full
    apply spec_bind (Vec.index_mut_usize_spec a.data i (by scalar_tac))
    rintro ⟨_,put⟩ h
    simp only [uncurry'_pair] at h
    simp [h.2,hi]

theorem relocate_exact {T : Type} (copy : core.marker.Copy T)
    (a : sat.WatchLists T) (src pos dst : Usize) (s t : sat.Span)
    (srcOK : src.val < a.spans.val.length) (dstOK : dst.val < a.spans.val.length)
    (source : a.spans.val[src.val] = s) (target : a.spans.val[dst.val] = t)
    (diff : src ≠ dst) (lo : s.start.val ≤ pos.val)
    (hi : pos.val < s.start.val + s.len.val) (fits : s.start.val + s.len.val ≤ a.data.val.length)
    (space : CanPush t a.data.val.length)
    (clone : copy.cloneInst.clone (a.data.val[pos.val]'(by omega)) = ok (a.data.val[pos.val]'(by omega))) :
    sat.WatchLists.relocate copy a src pos dst ⦃ out =>
      ∃ short : sat.Span, ∃ data : Vec T,
        short.start = s.start ∧ short.capacity = s.capacity ∧ short.len.val + 1 = s.len.val ∧
        data.val = a.data.val.set pos.val (a.data.val[s.start.val + s.len.val - 1]'(by omega)) ∧
        Pushed ⟨a.spans.set src short, data⟩ dst t (a.data.val[pos.val]'(by omega)) out ⦄ := by
  simp only [sat.WatchLists.relocate, sat.WatchLists.span, Vec.index_slice_index,
    Vec.index_mut_slice_index, lift, bind_ok, Std.bind_assoc]
  apply spec_bind (massert_spec _ diff)
  intro _ _
  apply spec_bind (Vec.index_usize_spec a.spans src srcOK)
  intro q hq
  rw [source] at hq
  subst q
  apply spec_bind (UScalar.add_spec (x := s.start) (y := UScalar.cast .Usize s.len) (by scalar_tac))
  intro stop hstop
  rw [U32.cast_Usize_val_eq] at hstop
  have lower : s.start ≤ pos := by scalar_tac
  have upper : pos < stop := by scalar_tac
  simp only [bind_ok, lower, upper, ite_true]
  apply spec_bind (massert_spec _ (by simp))
  intro _ _
  apply spec_bind (Vec.index_mut_usize_spec a.spans src srcOK)
  rintro ⟨q,put⟩ eq
  simp only [uncurry'_pair,source] at eq
  obtain ⟨hq,hp⟩ := eq
  subst q put
  apply spec_bind (take_exact copy s a.data.slice pos lo hi fits)
  rintro ⟨item,short,changed⟩ post
  obtain ⟨hw,hs,hc,hn,hd⟩ := post
  let after : sat.WatchLists T := ⟨a.spans.set src short, ⟨changed⟩⟩
  have valid : dst.val < after.spans.val.length := by simp [after,dstOK]
  have entry : after.spans.val[dst.val] = t := by
    simp only [after, Vec.set_val_eq]
    rw [List.getElem_set_ne (mt UScalar.eq_of_val_eq diff)]
    exact target
  have room : CanPush t after.data.val.length := by
    change CanPush t changed.val.length
    rw [hd,List.length_set]
    exact space
  change item = _ at hw
  subst item
  apply spec_mono (push_exact copy after dst t _ valid entry room clone)
  intro out result
  exact ⟨short,⟨changed⟩,hs,hc,hn,hd,result⟩


-- The operator matcher inspects a third byte only after a valid prefix.
def triple (a b : U8) : Prop :=
  ((a = 61#u8 ∨ a = 33#u8) ∧ b = 61#u8) ∨
  (a = 60#u8 ∧ b = 60#u8) ∨ (a = 62#u8 ∧ b = 62#u8)

def pair (a b : U8) : Prop :=
  triple a b ∨ ((a = 60#u8 ∨ a = 62#u8) ∧ b = 61#u8) ∨
  ((a = 43#u8 ∨ a = 45#u8) ∧ b = 58#u8) ∨
  (a = 126#u8 ∧ (b = 38#u8 ∨ b = 124#u8 ∨ b = 94#u8)) ∨
  (a = 94#u8 ∧ b = 126#u8) ∨
  (a = b ∧ (b = 38#u8 ∨ b = 124#u8 ∨ b = 43#u8 ∨ b = 45#u8 ∨ b = 42#u8))

def width (bytes : Slice U8) (n : Usize) : Prop :=
  let a := bytes.val[0]!
  let b := bytes.val[1]!
  (n.val = 3 ∧ 3 ≤ bytes.val.length ∧ triple a b ∧ bytes.val[2]! = b) ∨
  (n.val = 2 ∧ 2 ≤ bytes.val.length ∧ pair a b ∧
    ¬ (3 ≤ bytes.val.length ∧ triple a b ∧ bytes.val[2]! = b)) ∨
  (n.val = 1 ∧ ¬ (2 ≤ bytes.val.length ∧ pair a b))

set_option maxHeartbeats 7000000 in
theorem operator_exact (bs : Slice U8) (nonempty : 1 ≤ bs.val.length) :
    rtl.operator_len bs ⦃ n => width bs n ∧ n.val ≤ bs.val.length ⦄ := by
  simp only [rtl.operator_len]
  split
  next h =>
    have small : bs.val.length < 2 := by scalar_tac
    simp [width,nonempty,Nat.not_le.mpr small]
  next h =>
    have two : 2 ≤ bs.val.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec bs (0#usize) (by scalar_tac))
    intro a ha
    apply spec_bind (Slice.index_usize_spec bs (1#usize) (by scalar_tac))
    intro b hb
    have e0 : bs.val[0]! = a := by rw [getElem!_pos bs.val 0 (by omega),ha]; simp
    have e1 : bs.val[1]! = b := by rw [getElem!_pos bs.val 1 (by omega),hb]; simp
    simp only [width, e0, e1]
    clear ha hb e0 e1
    have byteEq (u v : U8) : u = v ↔ u.val = v.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    repeat' first
      | apply spec_bind (Slice.index_usize_spec bs (2#usize) (by scalar_tac))
        intro c hc
        have enough : 3 ≤ bs.val.length := by scalar_tac
        have e2 : bs.val[2]! = c := by rw [getElem!_pos bs.val 2 (by scalar_tac),hc]; simp
        simp only [e2]
      | split
    all_goals
      simp only [spec_ok, pair, triple, show bs.len > 2#usize ↔ 2 < bs.val.length by scalar_tac, byteEq] at *
      simp only [show (61#8#uscalar : U8).val = 61 by rfl,
        show (33#8#uscalar : U8).val = 33 by rfl,
        show (60#8#uscalar : U8).val = 60 by rfl,
        show (62#8#uscalar : U8).val = 62 by rfl,
        show (43#8#uscalar : U8).val = 43 by rfl,
        show (45#8#uscalar : U8).val = 45 by rfl,
        show (58#8#uscalar : U8).val = 58 by rfl,
        show (126#8#uscalar : U8).val = 126 by rfl,
        show (38#8#uscalar : U8).val = 38 by rfl,
        show (124#8#uscalar : U8).val = 124 by rfl,
        show (94#8#uscalar : U8).val = 94 by rfl,
        show (42#8#uscalar : U8).val = 42 by rfl] at *
      simp at *
    all_goals omega

#print axioms advance
#print axioms scan_first
#print axioms rup_replacement
#print axioms sat_replacement
#print axioms pivot_latest
#print axioms visit_exact
#print axioms copy_exact
#print axioms identifier
#print axioms byte_advance
#print axioms scan_quoted
#print axioms reachable_prefix
#print axioms first_closing_quote
#print axioms visit_event
#print axioms line_boundary
#print axioms block_boundary
#print axioms comment_exact
#print axioms protected_exact
#print axioms event_marker
#print axioms activity_order
#print axioms visits_balanced
#print axioms push_exact
#print axioms relocate_exact
#print axioms operator_exact
end Translation
