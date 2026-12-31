import Std

namespace Carry
def digit (b : Bool) := if b then 1 else (0 : Nat)
def total (a b c : Bool) := (a ^^ b) ^^ c
def next (a b c : Bool) := (a && b) || ((a ^^ b) && c)

theorem local_sum (a b c : Bool) :
    digit (total a b c) + 2 * digit (next a b c) = digit a + digit b + digit c := by
  cases a <;> cases b <;> cases c <;> decide

theorem increment (a c : Bool) : total a false c = (a ^^ c) ∧ next a false c = (a && c) := by
  cases a <;> cases c <;> decide

def weight : List Bool → Nat
  | [] => 0
  | x::xs => digit x + 2 * weight xs

def ripple : List (Bool × Bool) → Bool → List Bool × Bool
  | [], c => ([],c)
  | (a,b)::rest,c =>
    let out := ripple rest (next a b c)
    (total a b c :: out.1,out.2)

theorem ripple_value (inputs : List (Bool × Bool)) (c : Bool) :
    weight (ripple inputs c).1 + 2^inputs.length * digit (ripple inputs c).2 =
      weight (inputs.map Prod.fst) + weight (inputs.map Prod.snd) + digit c := by
  induction inputs generalizing c with
  | nil => simp [ripple,weight]
  | cons d rest ih =>
    obtain ⟨a,b⟩ := d
    specialize ih (next a b c)
    have localEq := local_sum a b c
    simp only [ripple,weight,List.length_cons,List.map_cons,Nat.pow_succ]
    rw [Nat.mul_right_comm (2^rest.length) 2]
    omega

theorem bounded (xs : List Bool) : weight xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons a rest ih =>
    simp only [weight,List.length_cons,Nat.pow_succ]
    unfold digit
    split <;> omega

-- The second operand in the outer addition is strictly a single bit.
-- The carry recorded for less() is relative to the truncated inner sum.
theorem second_carry (inputs : List (Bool × Bool)) (c : Bool) :
    let n := 2^inputs.length
    let prior := ripple inputs false
    let full := ripple inputs c
    weight full.1 = (weight prior.1 + digit c) % n ∧
    (full.2 && !prior.2) = decide (n ≤ weight prior.1 + digit c) := by
  have size (ds : List (Bool × Bool)) (b : Bool) : (ripple ds b).1.length = ds.length := by
    induction ds generalizing b with
    | nil => rfl
    | cons p ps ih => cases p; simp [ripple,ih]
  have bound (b : Bool) : weight (ripple inputs b).1 < 2^inputs.length := by
    simpa only [size] using bounded (ripple inputs b).1
  have f := bound false
  have g := bound c
  have a := ripple_value inputs false
  have b := ripple_value inputs c
  have one : digit c ≤ 1 := by cases c <;> decide
  dsimp only
  cases h : (ripple inputs false).2 <;> cases j : (ripple inputs c).2 <;>
    simp only [h,j,digit,Bool.false_eq_true,ite_false,ite_true,Nat.mul_zero,Nat.mul_one] at a b
  all_goals
    have small := show (if c then 1 else 0 : Nat) ≤ 1 from one
    simp only [digit,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false]
    constructor
    · first
      | rw [Nat.mod_eq_of_lt (by omega)]; omega
      | rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    · symm
      first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
#print axioms local_sum
#print axioms increment
#print axioms ripple_value
#print axioms bounded
#print axioms second_carry

end Carry
