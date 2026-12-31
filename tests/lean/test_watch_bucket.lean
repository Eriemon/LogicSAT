import test_rup_force

open Aeneas Aeneas.Std Result
open Aeneas.Std.WP ForceCheck
namespace WatchBucket

def polarity (x : I32) : Nat := if x < 0#i32 then 1 else 0
def address (x : I32) : Nat := (magnitude x).val * 2 + polarity x

theorem size_room : 4294967295 ≤ UScalar.max .Usize := by
  scalar_tac

theorem bucket_correct (x : I32) (bound : (magnitude x).val < 2147483648) :
    logicsat.sat.bucket x ⦃ z => z.val = address x ⦄ := by
  have size := size_room
  have sign : (core.convert.num.FromUsizeBool.from (x < 0#i32)).val = polarity x := by
    by_cases h : x < 0#i32 <;> simp [core.convert.num.FromUsizeBool.from, polarity, h]
  have small : polarity x ≤ 1 := by unfold polarity; split <;> decide
  have two : (2#usize).val = 2 := by simp
  simp only [logicsat.sat.bucket, unsigned_abs_correct, lift, bind_ok]
  apply spec_bind (UScalar.mul_spec (x := UScalar.cast .Usize (magnitude x))
    (y := 2#usize) (by rw [U32.cast_Usize_val_eq, two]; omega))
  intro v hv
  rw [U32.cast_Usize_val_eq, two] at hv
  apply spec_mono (UScalar.add_spec (x := v)
    (y := core.convert.num.FromUsizeBool.from (x < 0#i32)) (by rw [sign]; omega))
  intro w hw
  rw [hw, sign, hv]
  rfl

theorem packed (n : Nat) : (n*2 ||| 1) = n*2 + 1 := by
  have q : (n*2 ||| 1) / 2 = n := by rw [Nat.or_div_two]; simp
  have r : (n*2 ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.mpr (Or.inr rfl)
  omega

theorem key_address (x : I32) (bound : (magnitude x).val < 2147483648) :
    logicsat.rup.key x ⦃ z => z.val = address x ⦄ := by
  have shift : (⟨(magnitude x).bv.shiftLeft 1⟩ : U32).val = (magnitude x).val * 2 := by
    change ((magnitude x).bv <<< 1).toNat = (magnitude x).bv.toNat * 2
    have h : (magnitude x).bv.toNat * 2 < 2^32 := by
      change (magnitude x).val * 2 < 4294967296
      omega
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]
  rw [key_correct, spec_ok, UScalar.val_or, shift]
  by_cases h : x < 0#i32 <;> simp [core.convert.num.FromU32Bool.from, address, polarity, h, packed]

-- Even and odd slots are the only slots used by one variable.
theorem same_slot (x : I32) (n : Nat)
    (bound : (magnitude x).val ≤ n) (limit : n ≤ 2147483647) :
    logicsat.sat.bucket x ⦃ slot =>
      slot.val < 2*n + 2 ∧ slot.val / 2 = (magnitude x).val ∧
      slot.val % 2 = polarity x ∧
      (logicsat.rup.key x ⦃ k => k.val = slot.val ⦄) ⦄ := by
  have room : (magnitude x).val < 2147483648 := by omega
  apply spec_mono (bucket_correct x room)
  intro slot hs
  rw [hs]
  refine ⟨?_, ?_, ?_, key_address x room⟩ <;> unfold address polarity <;> split <;> omega

theorem flip_slot (k : U32) :
    (opposite k).val / 2 = k.val / 2 ∧
    (opposite k).val % 2 = 1 - k.val % 2 := by
  rw [opposite, index, U32.cast_Usize_val_eq, UScalar.val_xor]
  have one : (1#u32).val = 1 := by rfl
  rw [one]
  refine ⟨by rw [Nat.xor_div_two]; simp, ?_⟩
  have eq := Nat.xor_mod_two_eq_one (a := k.val) (b := 1)
  omega

-- Discharge both indexing conditions of the source-level force proof
-- from the formula's table length, rather than assuming them at each use.
theorem force_in_range (x : I32) (n : Nat) (a : Slice Bool) (t : alloc.vec.Vec U32)
    (bound : (magnitude x).val ≤ n) (limit : n ≤ 2147483647)
    (size : a.length = 2*n + 2) (capacity : t.val.length < Usize.max) :
    logicsat.rup.key x ⦃ k =>
      k.val = address x ∧
      ∃ ha : (index k).val < a.length, ∃ hb : (opposite k).val < a.length,
        (logicsat.rup.force a t k ⦃ result => outcome a t k ha hb result ⦄) ⦄ := by
  apply spec_mono (key_address x (by omega))
  intro k hk
  have p : polarity x ≤ 1 := by unfold polarity; split <;> decide
  have hi : k.val < 2*n+2 := by rw [hk, address]; omega
  have ha : (index k).val < a.length := by rw [index, U32.cast_Usize_val_eq, size]; exact hi
  have hb : (opposite k).val < a.length := by
    have q := (flip_slot k).1
    omega
  exact ⟨hk, ha, hb, force_correct a t k ha hb capacity⟩

#print axioms flip_slot
#print axioms force_in_range
#print axioms packed
#print axioms size_room
#print axioms bucket_correct
#print axioms key_address
#print axioms same_slot
end WatchBucket
