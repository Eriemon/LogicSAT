import test_boundaries

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace MachineFlags
open Float.Model Float.Model.UnpackedFloat Boundaries SearchChain

-- Normal completion of UCOMISD/VUCOMISD, in ZF, PF, CF order.
-- Unordered is a distinct outcome; reversing <= is not equivalent.
def flags : Option Ordering → Bool × Bool × Bool
  | none => (true,true,true)
  | some .eq => (true,false,false)
  | some .lt => (false,false,true)
  | some .gt => (false,false,false)

def above (status : Bool × Bool × Bool) := !status.1 && !status.2.2
def belowOrEqual (status : Bool × Bool × Bool) := status.1 || status.2.2

theorem flag_cases (r : Option Ordering) :
    above (flags r) = (r == some .gt) ∧
    belowOrEqual (flags r) = !(r == some .gt) ∧
    (flags r).2.1 = r.isNone := by
  cases r with
  | none => decide
  | some c => cases c <;> decide

theorem reverse_order (x y : UnpackedFloat) :
    y.compare x = (x.compare y).map Ordering.swap := by
  cases x <;> cases y <;> try rfl
  all_goals cases_type Sign <;> cases_type Sign <;> try rfl
  all_goals
    rename_i m e h n f g
    have exp : compare f e = (compare e f).swap := _root_.Std.OrientedOrd.eq_swap
    have man : compare n m = (compare m n).swap := _root_.Std.OrientedOrd.eq_swap
    simp [UnpackedFloat.compare,exp,man,Ordering.swap_then]

def status (x y : Float) := flags (x.toModel.unpack.compare y.toModel.unpack)

theorem threshold (x y : Float) :
    above (status x y) = Float.lt y x ∧
    belowOrEqual (status x y) = !(Float.lt y x) := by
  have test : Float.lt y x = (y.toModel.unpack.compare x.toModel.unpack == some .lt) := by
    change decide ((y.toModel.unpack.compare x.toModel.unpack == some .lt) = true) = _
    cases y.toModel.unpack.compare x.toModel.unpack with
    | none => decide
    | some c => cases c <;> decide
  rw [test, reverse_order x.toModel.unpack y.toModel.unpack]
  unfold status
  generalize x.toModel.unpack.compare y.toModel.unpack = r
  cases r with
  | none => decide
  | some c => cases c <;> decide

-- Both the comparison and its complement use the rounded growth value.
theorem threshold_words (x y : UInt64) :
    let a := Float.ofBits x
    let b := Float.ofBits y
    above (status a b) = Float.lt b a ∧
    belowOrEqual (status a b) = !(Float.lt b a) := threshold _ _

theorem branch_scores (scores : Slice Float) (b factor bound scale : Float) :
    sat.next_bump (operations (fun a c => a+c) (fun a => a*factor)
      (fun a => a*scale) (fun a => Float.lt bound a)) scores b ⦃ out =>
        let n := product b factor
        (out.1, out.2.val) =
          if belowOrEqual (status n bound) then (n,scores.val)
          else (product n scale,scores.val.map (fun x => product x scale)) ⦄ := by
  apply spec_mono (machine_scores scores b factor bound scale)
  intro out h
  dsimp only at h ⊢
  rw [(threshold _ _).2,h]
  cases Float.lt bound (product b factor) <;> rfl

#print axioms flag_cases
#print axioms reverse_order
#print axioms threshold
#print axioms threshold_words
#print axioms branch_scores

end MachineFlags
