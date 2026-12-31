import test_binary64

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Boundaries
open Binary SearchChain Translation

def product (x y : Float) : Float :=
  Float.ofModel (Float.Model.pack (times x.toModel.unpack y.toModel.unpack))

def sum (x y : Float) : Float :=
  Float.ofModel (Float.Model.pack (plus x.toModel.unpack y.toModel.unpack))

theorem mul_value (x y : Float) : x * y = product x y :=
  congrArg (fun z => Float.ofModel (Float.Model.pack z)) (mul_spec _ _)

theorem add_value (x y : Float) : x + y = sum x y :=
  congrArg (fun z => Float.ofModel (Float.Model.pack z)) (add_spec _ _)

-- Parameters are already rounded binary64 constants. Repack the growth
-- product before testing the threshold, and again after the scale.
theorem machine_scores (xs : Slice Float) (b factor bound scale : Float) :
    sat.next_bump
      (operations (fun a c => a+c) (fun a => a*factor) (fun a => a*scale)
        (fun a => Float.lt bound a)) xs b ⦃ out =>
      let grown := product b factor
      (out.1, out.2.val) =
        if Float.lt bound grown then (product grown scale, xs.val.map (fun x => product x scale))
        else (grown,xs.val) ⦄ := by
  apply spec_mono (rescale_exact _ _ _ _ _ _)
  intro out h
  simpa only [mul_value] using h

theorem score_step (x b factor bound scale : Float) :
    let next := b * factor
    let score := x + b
    (if Float.lt bound next then (score * scale).toBits else score.toBits) =
      if Float.lt bound (product b factor)
      then (product (sum x b) scale).toBits else (sum x b).toBits := by
  simp only [mul_value,add_value]

-- A successful protected token makes progress and cannot skip past
-- the suffix. An unterminated string cannot be accepted as a name.
theorem protected_progress (bs : Slice U8) :
    rtl.protected_len bs ⦃ r => tokenResult bs r ∧
      ∀ n, r = some n → 0 < n.val ∧ n.val ≤ bs.val.length ⦄ := by
  apply spec_mono (protected_exact bs)
  intro r hr
  refine ⟨hr,?_⟩
  intro n eq
  subst r
  unfold tokenResult at hr
  split at hr
  · contradiction
  split at hr
  · obtain ⟨k,id,rest⟩ := hr
    cases id
    exact ⟨rest.1.1,rest.1.2.1⟩
  split at hr
  · obtain ⟨k,first,h⟩ := hr
    have le := first.1.2.1
    split at h
    · contradiction
    obtain ⟨m,id,last⟩ := h
    cases id
    omega
  contradiction

theorem operator_progress (bs : Slice U8) (positive : 1 ≤ bs.val.length) :
    rtl.operator_len bs ⦃ n => width bs n ∧ 0 < n.val ∧ n.val ≤ bs.val.length ⦄ := by
  apply spec_mono (operator_exact bs positive)
  rintro n ⟨w,le⟩
  refine ⟨w,?_,le⟩
  unfold width at w
  rcases w with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega

theorem comment_progress (bs : Slice U8) (block : Bool) :
    rtl.comment_len bs block ⦃ r => commentResult bs block r ∧
      ∀ n, r = some n → 2 + n.val ≤ 2 + bs.val.length ∧ (block = true → 2 ≤ n.val) ⦄ := by
  apply spec_mono (comment_exact bs block)
  rintro r h
  refine ⟨h,?_⟩
  intro n eq
  subst r
  obtain ⟨k,scan,stop⟩ := h
  split at stop
  · obtain ⟨m,id,len⟩ := stop
    cases id
    refine ⟨by omega,?_⟩
    intro yes
    rw [ite_eq_left yes] at scan
    have := scan.1.1
    omega
  split at stop
  · contradiction
  cases stop
  rw [ite_eq_right (by assumption)] at scan
  have := scan.1.2.1
  exact ⟨by omega,fun yes => by contradiction⟩

#print axioms mul_value
#print axioms add_value
#print axioms machine_scores
#print axioms score_step
#print axioms protected_progress
#print axioms operator_progress
#print axioms comment_progress

end Boundaries
