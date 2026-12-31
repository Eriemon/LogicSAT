import test_machine_flags

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace ScoreOrder
abbrev Word := BitVec 64

-- Signed shift, logical shift and XOR are all fixed-width operations.
def key (x : Word) := x ^^^ ((x.sshiftRight 63) >>> 1)

theorem sign (x : Word) : (key x).msb = x.msb := by
  simp only [key,BitVec.msb_eq_getLsbD_last,BitVec.getLsbD_xor,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_sshiftRight]
  simp

theorem payload (x : Word) :
    (key x).setWidth 63 = if x.msb then ~~~(x.setWidth 63) else x.setWidth 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have top : (x.sshiftRight 63).getLsbD (1+i) = x.msb := by
    rw [BitVec.getLsbD_sshiftRight]
    simp [show 1+i < 64 by omega,show ¬63+(1+i) < 64 by omega]
  cases bit : x.msb <;>
    simp [key,BitVec.getLsbD_ushiftRight,bound,top,bit]

def rank (x : Word) : Int :=
  if x.msb then -1 - Int.ofNat (x.setWidth 63).toNat else Int.ofNat (x.setWidth 63).toNat

theorem signed_split (x : Word) :
    x.toInt = Int.ofNat (x.setWidth 63).toNat - (if x.msb then 9223372036854775808 else 0) := by
  have range := x.isLt
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth,BitVec.msb_eq_decide]
  simp only [decide_eq_true_eq]
  norm_num at range ⊢
  split <;> split <;> omega

theorem key_rank (x : Word) : (key x).toInt = rank x := by
  rw [signed_split,sign,payload,rank]
  have small := (x.setWidth 63).isLt
  cases x.msb <;> simp [BitVec.toNat_not]
  omega

theorem exact (x y : Word) :
    (key x).slt (key y) = true ↔ rank x < rank y := by
  rw [BitVec.slt_iff_toInt_lt,key_rank,key_rank]

theorem involution (x : Word) : key (key x) = x := by
  have id : (key x).sshiftRight 63 = x.sshiftRight 63 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    rw [BitVec.getLsbD_sshiftRight,BitVec.getLsbD_sshiftRight,sign]
    by_cases zero : i = 0
    · subst i
      have h := sign x
      simp only [BitVec.msb_eq_getLsbD_last] at h
      simpa using h
    simp [show ¬ 63+i < 64 by omega]
  unfold key at id ⊢
  rw [id,BitVec.xor_assoc,BitVec.xor_self]
  simp

theorem no_alias (x y : Word) : rank x = rank y ↔ x = y := by
  rw [← key_rank,← key_rank,BitVec.toInt_inj]
  constructor
  · intro eq
    have h := congrArg key eq
    simpa only [involution] using h
  · exact congrArg key

-- The variable number breaks ties only for equal bit patterns.
def order (x y : Word) (i j : Nat) :=
  (compare (key y).toInt (key x).toInt).then (compare i j)

theorem order_exact (x y : Word) (i j : Nat) :
    order x y i j = .lt ↔ rank y < rank x ∨ x = y ∧ i < j := by
  rw [order,Ordering.then_eq_lt,Int.compare_eq_lt,Nat.compare_eq_lt,
      compare_eq_iff_eq,key_rank,key_rank,no_alias,eq_comm (a := y)]

theorem transitive (x y z : Word) (i j k : Nat)
    (xy : order x y i j = .lt) (yz : order y z j k = .lt) :
    order x z i k = .lt := by
  rw [order_exact] at xy yz ⊢
  rcases xy with lt | ⟨rfl,lt⟩ <;> rcases yz with next | ⟨rfl,next⟩
  · exact .inl (lt_trans next lt)
  · exact .inl lt
  · exact .inl next
  · exact .inr ⟨rfl,lt_trans lt next⟩

#print axioms sign
#print axioms payload
#print axioms signed_split
#print axioms key_rank
#print axioms exact
#print axioms involution
#print axioms no_alias
#print axioms order_exact
#print axioms transitive

end ScoreOrder
