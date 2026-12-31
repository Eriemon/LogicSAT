import test_watch_bucket

open Aeneas Aeneas.Std Result
open Aeneas.Std.WP
open logicsat
namespace CDCLSource

-- Physical post-state of the removal, including storage outside the span.
-- pos is an absolute offset into data, not an index relative to span.start.
theorem take_exact {T : Type} (copy : core.marker.Copy T)
    (s : sat.Span) (data : Slice T) (pos : Usize)
    (lo : s.start.val ≤ pos.val) (hi : pos.val < s.start.val + s.len.val)
    (fits : s.start.val + s.len.val ≤ data.val.length) :
    sat.take_watch copy s data pos ⦃ result =>
      result.1 = data.val[pos.val]'(Nat.lt_of_lt_of_le hi fits) ∧
      result.2.1.start = s.start ∧ result.2.1.capacity = s.capacity ∧
      result.2.1.len.val + 1 = s.len.val ∧
      result.2.2.val = data.val.set pos.val
        (data.val[s.start.val + s.len.val - 1]'(by omega)) ⦄ := by
  have hpos := Nat.lt_of_lt_of_le hi fits
  have one : (1#u32).val = 1 := by rfl
  simp only [sat.take_watch, lift, bind_ok]
  apply spec_bind (Slice.index_usize_spec data pos hpos)
  intro watch hw
  apply spec_bind (UScalar.sub_spec (x := s.len) (y := 1#u32) (by rw [one]; omega))
  intro n hn
  rw [one] at hn
  have within : s.start.val + (UScalar.cast .Usize n).val < data.val.length := by
    rw [U32.cast_Usize_val_eq]
    omega
  apply spec_bind (UScalar.add_spec (x := s.start) (y := UScalar.cast .Usize n)
    (by scalar_tac))
  intro last hl
  have hlast : last.val < data.length := hl ▸ within
  apply spec_bind (Slice.index_usize_spec data last hlast)
  intro replacement hr
  apply spec_bind (Slice.update_spec data pos replacement hpos)
  intro changed hc
  rw [U32.cast_Usize_val_eq] at hl
  have index : last.val = s.start.val + s.len.val - 1 := by omega
  rw [spec_ok]
  refine ⟨hw, rfl, rfl, ?_, ?_⟩
  · change n.val + 1 = s.len.val
    omega
  · rw [hc, Slice.set_val_eq, hr]
    simp only [index]

def marker (seen : Slice Bool) (x pivot level : Usize) (inRange : x.val < seen.length) :
    Bool × Slice Bool :=
  if x = pivot ∨ level = 0#usize ∨ seen.val[x.val]'inRange then (false, seen)
  else (true, seen.set x true)

theorem mark_exact (seen : Slice Bool) (x pivot level : Usize)
    (h : x.val < seen.length) :
    sat.mark_cut seen x pivot level ⦃ result => result = marker seen x pivot level h ⦄ := by
  unfold sat.mark_cut marker
  by_cases e : x = pivot
  · simp [e]
  by_cases z : level = 0#usize
  · simp [e, z]
  simp only [e, z, false_or, ite_false]
  apply spec_bind (Slice.index_usize_spec seen x h)
  intro b hb
  subst b
  split
  · simp
  · apply spec_bind (Slice.update_spec seen x true h)
    intro next he
    simp [he]

def keepSpec (k : Usize) (lit old : I32) (level : Usize) (derived : Bool) : Option Usize :=
  if old ≠ lit then none
  else if level.val ≤ k.val then some k
  else if level.val = k.val + 1 ∧ derived = false then some level
  else none

theorem keep_exact (k : Usize) (lit old : I32) (level : Usize) (derived : Bool) :
    sat.keep_level k lit old level derived ⦃ result =>
      result = keepSpec k lit old level derived ⦄ := by
  unfold sat.keep_level keepSpec
  by_cases eq : old = lit
  · subst old
    by_cases h : level ≤ k
    · simp [h, show level.val ≤ k.val from h]
    have gt : k.val < level.val := Nat.lt_of_not_ge h
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
      ite_eq_right h, ite_eq_right (Nat.not_le.mpr gt)]
    apply spec_bind (UScalar.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    intro next hn
    have iffNext : level = next ↔ level.val = k.val + 1 := by
      constructor <;> intro <;> scalar_tac
    by_cases eqLevel : level = next
    · cases derived <;> simp [eqLevel, hn]
    · simp [eqLevel, mt iffNext.mpr eqLevel]
  · simp [eq]

-- Sequential composition of the extracted production function. The
-- short-circuit on failure is essential: later decisions cannot rescue a gap.
structure Request where
  lit : I32
  old : I32
  level : Usize
  implied : Bool

def scan (k : Usize) : List Request → Result Usize
  | [] => ok k
  | a :: rest => do
    let step ← sat.keep_level k a.lit a.old a.level a.implied
    match step with
    | none => ok k
    | some j => scan j rest

def covers (k j : Usize) (xs : List Request) : Prop :=
  k.val ≤ j.val ∧ j.val ≤ k.val + xs.length ∧
  ∀ i : Nat, k.val < i → i ≤ j.val →
    ∃ a ∈ xs, a.level.val = i ∧ a.old = a.lit ∧ a.implied = false

theorem scan_covers (k : Usize) (xs : List Request) :
    scan k xs ⦃ j => covers k j xs ⦄ := by
  induction xs generalizing k with
  | nil =>
    rw [scan, spec_ok]
    unfold covers
    simp
  | cons a rest ih =>
    rw [scan]
    apply spec_bind (keep_exact k a.lit a.old a.level a.implied)
    intro step eq
    subst step
    have stop : covers k k (a :: rest) := by
      unfold covers
      exact ⟨Nat.le_refl _, by omega, by intros; omega⟩
    unfold keepSpec
    split
    · exact (spec_ok _).mpr stop
    next j same =>
      split at same
      · contradiction
      split at same
      · have eq := Option.some.inj same
        subst j
        apply spec_mono (ih k)
        intro j h
        obtain ⟨low, high, more⟩ := h
        refine ⟨low, ?_, ?_⟩
        · rw [List.length_cons]; omega
        · intro i hi le
          obtain ⟨b, mem, detail⟩ := more i hi le
          exact ⟨b, List.mem_cons_of_mem _ mem, detail⟩
      split at same
      next add =>
        have eq := Option.some.inj same
        subst j
        have sameLit : a.old = a.lit := by by_contra h; contradiction
        apply spec_mono (ih a.level)
        intro j h
        obtain ⟨low, high, more⟩ := h
        refine ⟨by omega, ?_, ?_⟩
        · rw [List.length_cons]; omega
        · intro i hi le
          by_cases first : i = a.level.val
          · exact ⟨a, List.mem_cons_self .., first.symm, sameLit, add.2⟩
          obtain ⟨b, mem, detail⟩ := more i (by omega) le
          exact ⟨b, List.mem_cons_of_mem _ mem, detail⟩
      next => contradiction

#print axioms scan_covers
#print axioms take_exact
#print axioms mark_exact
#print axioms keep_exact
end CDCLSource
