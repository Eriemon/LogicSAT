import Logicsat

open Aeneas Aeneas.Std Result
open Aeneas.Std.WP
namespace ForceCheck

-- The assigned array uses adjacent slots for opposite polarities.
abbrev index (l : U32) : Usize := UScalar.cast .Usize l
abbrev opposite (l : U32) : Usize := index (l ^^^ 1#u32)

-- The magnitude is an unsigned word, including at the i32 minimum.
def magnitude (l : I32) : U32 :=
  IScalar.hcast .U32 (if l < 0#i32 then IScalar.wrapping_sub 0#i32 l else l)

theorem unsigned_abs_correct (l : I32) :
    logicsat.core.num.I32.unsigned_abs l = ok (magnitude l) := by
  by_cases h : l < 0#i32 <;>
    simp [logicsat.core.num.I32.unsigned_abs, logicsat.core.num.I32.wrapping_abs,
      logicsat.core.num.I32.is_negative, logicsat.core.num.I32.wrapping_neg,
      bind_ok, magnitude, h, core.num.I32.wrapping_sub]

-- This states precisely the 32-bit result, without assuming a wider host integer.
theorem key_correct (l : I32) :
    logicsat.rup.key l =
      ok ((⟨(magnitude l).bv.shiftLeft 1⟩ : U32) |||
        core.convert.num.FromU32Bool.from (l < 0#i32)) := by
  simp only [logicsat.rup.key, unsigned_abs_correct, lift, bind_ok]
  have shift : (magnitude l <<< 1#i32) =
      ok (⟨(magnitude l).bv.shiftLeft 1⟩ : U32) := by rfl
  rw [shift, bind_ok]

theorem holds_correct (a : Slice Bool) (l : I32)
    (inBounds : (index (magnitude l)).val < a.length) :
    logicsat.sat.holds a l ⦃ b =>
      b = decide (a.val[(index (magnitude l)).val]'inBounds = decide (l > 0#i32)) ⦄ := by
  simp only [logicsat.sat.holds, unsigned_abs_correct, lift, bind_ok]
  apply spec_bind (Slice.index_usize_spec a (index (magnitude l)) inBounds)
  intro v hv
  have eqBool : ∀ x y : Bool, (x == y) = decide (x = y) := by decide
  simp [spec_ok, hv, eqBool]

-- Describe the complete post-state, including the order of the trail.
def outcome (a : Slice Bool) (t : alloc.vec.Vec U32) (l : U32)
    (ha : (index l).val < a.length) (hb : (opposite l).val < a.length)
    (result : Bool × Slice Bool × alloc.vec.Vec U32) : Prop :=
  if a.val[(opposite l).val]'hb then
    result = (false, a, t)
  else if a.val[(index l).val]'ha then
    result = (true, a, t)
  else
    result.1 = true ∧ result.2.1 = a.set (index l) true ∧
      result.2.2.val = t.val ++ [l]

theorem force_correct (a : Slice Bool) (t : alloc.vec.Vec U32) (l : U32)
    (ha : (index l).val < a.length) (hb : (opposite l).val < a.length)
    (capacity : t.val.length < Usize.max) :
    logicsat.rup.force a t l ⦃ result => outcome a t l ha hb result ⦄ := by
  simp only [logicsat.rup.force, lift, bind_ok]
  apply spec_bind (Slice.index_usize_spec a (opposite l) hb)
  intro other ho
  subst other
  unfold outcome
  split
  · simp [spec_ok, *]
  · apply spec_bind (Slice.index_usize_spec a (index l) ha)
    intro current hc
    subst current
    split
    · simp [spec_ok, *]
    · apply spec_bind (Slice.update_spec a (index l) true ha)
      intro updated hu
      apply spec_bind (alloc.vec.Vec.push_spec t l capacity)
      intro appended ht
      simp [spec_ok, *]

#print axioms unsigned_abs_correct
#print axioms key_correct
#print axioms holds_correct
#print axioms force_correct
end ForceCheck
