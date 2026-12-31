import test_incremental

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Binary
open Float.Model Float.Model.UnpackedFloat SearchChain


def exactBits (n k : Nat) : ExtendedMantissa :=
  (⟨n,false,false⟩ : ExtendedMantissa) >>> k

theorem shift_succ (n k : Nat) :
    exactBits n (k+1) = (exactBits n k).shiftRightOne := by
  change Nat.iterate ExtendedMantissa.shiftRightOne (k+1) _ = _
  exact Function.iterate_succ_apply' _ _ _

theorem shift_exact (n k : Nat) :
    (exactBits n k).mantissa = n / 2^k ∧
    ((exactBits n k).roundBit || (exactBits n k).stickyBit) = (n % 2^k != 0) := by
  induction k with
  | zero =>
    change n = n/2^0 ∧ false = (n%2^0 != 0)
    simp [Nat.mod_one]
  | succ k ih =>
    rw [shift_succ]
    simp only [ExtendedMantissa.shiftRightOne,ih.1,ih.2,Nat.pow_succ,Nat.mod_mul,
      Nat.div_div_eq_div_mul]
    rcases (show n / 2^k % 2 = 0 ∨ n / 2^k % 2 = 1 by omega) with h|h
    · simp [h]
    · simp [h]

theorem rounding (n k : Nat) :
    (exactBits n k).roundedMantissa = nearestEven n (2^k) := by
  rw [← Analysis.bit_round_exact]
  cases k with
  | zero => rfl
  | succ k =>
    have bits := shift_exact n k
    have upper := (shift_exact n (k+1)).1
    rw [shift_succ] at upper ⊢
    simp only [ExtendedMantissa.roundedMantissa,ExtendedMantissa.shiftRightOne] at upper ⊢
    rw [upper]
    simp only [Analysis.bitRound,Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow,bits.1,bits.2]
    by_cases guard : n / 2^k % 2 = 1
    · rw [guard]
      by_cases sticky : n % 2^k = 0
      · simp [sticky,ExtendedMantissa.accuracy, Accuracy.roundToNearestEven]
        split <;> omega
      · rw [bne_iff_ne.mpr sticky]
        rfl
    · have off : n / 2^k % 2 = 0 := by omega
      rw [off]
      by_cases sticky : n % 2^k = 0
      · rw [sticky]; rfl
      · rw [bne_iff_ne.mpr sticky]; rfl

-- binary64 rounds a dyadic m * 2^e on a grid no finer than 2^-1074.
-- Use exact integer quotient/remainder and a possible carry renormalization.
def grid (m : Nat) (e : Int) : Int := max (m.log2 + (e : Int) - 52) (-1074)

theorem grid_eq (m : Nat) (e : Int) :
    Format.binary64.targetExponent (totalExponent m e) = grid m e := by
  have prec : Format.binary64.mantissaBits = 53 := by decide
  have smallest : Format.binary64.minExponent = -1074 := by decide
  rw [Format.targetExponent,totalExponent,prec,smallest,grid]
  congr 1
  omega

def scaled (s : Sign) (m : Nat) (e : Int) : UnpackedFloat :=
  let k := (grid m e - e).toNat
  let q := nearestEven m (2^k)
  let e' := e + k
  let carry := (grid q e' - e').toNat
  let bits := q / 2^carry
  if h : bits = 0 then .zero s else .finite s bits (e' + carry) (Nat.pos_of_ne_zero h)

theorem shifted (m : Nat) (e : Int) :
    shiftToTargetExponent Format.binary64 m e .exact =
    (exactBits m (grid m e-e).toNat,e + (grid m e-e).toNat) := by
  rw [shiftToTargetExponent,grid_eq]
  rfl

theorem scaled_exact (s : Sign) (m : Nat) (e : Int) :
    roundWithAccuracy Format.binary64 s m e .exact = scaled s m e := by
  simp only [roundWithAccuracy,shifted,rounding,scaled,(shift_exact _ _).1]

def encodeDyadic (s : Sign) (n : Nat) (e : Int) : UnpackedFloat :=
  let pad := (e-grid n e).toNat
  scaled s (n * 2^pad) (e - pad)

theorem encode_exact (s : Sign) (n : Nat) (e : Int) :
    round Format.binary64 s n e = encodeDyadic s n e := by
  simp only [round,grid_eq,decreaseExponent,Nat.shiftLeft_eq,scaled_exact,encodeDyadic]

-- Exact signed coefficients aligned to the smaller exponent. Rounding
-- happens once, after addition, so cancellation is handled before scaling.
def coefficient (s : Sign) (m : Nat) (e low : Int) : Int :=
  s.apply (↑(m * 2^(e-low).toNat : Nat))

def fromInteger (z e : Int) : UnpackedFloat :=
  if z < 0 then encodeDyadic .negative (-z).toNat e
  else if z = 0 then .zero .positive
  else encodeDyadic .positive z.toNat e

theorem normalized (z e : Int) :
    UnpackedFloat.normalize Format.binary64 z e .positive = fromInteger z e := by
  unfold UnpackedFloat.normalize fromInteger
  split
  next h =>
    have neg : z < 0 := compare_lt_iff_lt.mp h
    rw [ite_eq_left neg,encode_exact]
  next h =>
    have eq : z = 0 := compare_eq_iff_eq.mp h
    subst z
    simp
  next h =>
    have pos : 0 < z := compare_gt_iff_gt.mp h
    rw [ite_eq_right (not_lt_of_ge pos.le),ite_eq_right (Ne.symm pos.ne),encode_exact]

def plus : UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .notANumber, _ | _, .notANumber => .notANumber
  | .zero s, .zero t => if s == .negative && t == .negative then .zero .negative else .zero .positive
  | .zero _, y => y
  | x, .zero _ => x
  | .infinity s, .infinity t => if s == t then .infinity s else .notANumber
  | .infinity s, _ | _, .infinity s => .infinity s
  | .finite s m a _, .finite t n b _ =>
    let k := min a b
    fromInteger (coefficient s m a k + coefficient t n b k) k

def times : UnpackedFloat → UnpackedFloat → UnpackedFloat
  | .notANumber, _ | _, .notANumber => .notANumber
  | .infinity _, .zero _ | .zero _, .infinity _ => .notANumber
  | .finite s m a _, .finite t n b _ => scaled (s*t) (m*n) (a+b)
  | .infinity s, .finite t .. | .finite s .., .infinity t | .infinity s, .infinity t =>
      .infinity (s*t)
  | .zero s, .finite t .. | .finite s .., .zero t | .zero s, .zero t => .zero (s*t)

theorem add_spec (a b : UnpackedFloat) :
    UnpackedFloat.add Format.binary64 a b = plus a b := by
  cases a <;> cases b <;> try rfl
  case zero.zero s t => cases s <;> cases t <;> rfl
  case finite.finite s m x h t n y l =>
    simp only [UnpackedFloat.add,plus,coefficient,decreaseExponent,
      Nat.shiftLeft_eq,normalized]

theorem mul_spec (a b : UnpackedFloat) :
    UnpackedFloat.mul Format.binary64 a b = times a b := by
  cases a <;> cases b <;> first | rfl | exact scaled_exact ..

-- Quantification is over every source word, with the NaN normalization
-- of Lean's Float.ofBits. The compiler's external primitive is separate.
theorem float_add (a b : Float) :
    (a+b).toBits = (Float.Model.pack (plus a.toModel.unpack b.toModel.unpack)).toBits :=
  congrArg (fun y => (Float.Model.pack y).toBits) (add_spec _ _)

theorem float_mul (a b : Float) :
    (a*b).toBits = (Float.Model.pack (times a.toModel.unpack b.toModel.unpack)).toBits :=
  congrArg (fun y => (Float.Model.pack y).toBits) (mul_spec _ _)

theorem all_inputs (a b : UInt64) :
    let x := Float.ofBits a
    let y := Float.ofBits b
    (x+y).toBits = (Float.Model.pack (plus x.toModel.unpack y.toModel.unpack)).toBits ∧
    (x*y).toBits = (Float.Model.pack (times x.toModel.unpack y.toModel.unpack)).toBits :=
  ⟨float_add _ _,float_mul _ _⟩

#print axioms shift_succ
#print axioms shift_exact
#print axioms rounding
#print axioms grid_eq
#print axioms shifted
#print axioms scaled_exact
#print axioms encode_exact
#print axioms normalized
#print axioms add_spec
#print axioms mul_spec
#print axioms float_add
#print axioms float_mul
#print axioms all_inputs

end Binary
