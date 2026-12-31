import test_translation

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat Translation

-- The byte-scanner candidate is archived separately from the release source.
namespace CandidateRadix

def sizeDigit (b : U8) := (48#u8 ≤ b ∧ b ≤ 57#u8) ∨ b = 95#u8

theorem digit_scan (bs : Slice U8) (q : Usize) (fit : q.val ≤ bs.val.length) :
    rtl.base_prefix_loop0 bs q 0#usize ⦃ k =>
      k = q ↔ ∀ j < q.val, sizeDigit bs.val[j]! ⦄ := by
  unfold rtl.base_prefix_loop0
  apply spec_mono (P₀ := First 0 q.val (fun j => sizeDigit bs.val[j]!))
  · apply scan_first (0#usize) q.val (fun j => sizeDigit bs.val[j]!) _ (by scalar_tac)
    intro i h
    simp only [rtl.base_prefix_loop0.body]
    split
    next valid =>
      have hi : i.val < q.val := valid
      apply spec_bind (Slice.index_usize_spec bs i (by scalar_tac))
      intro b hb
      have eq : bs.val[i.val]! = b := by rw [getElem!_pos bs.val _ (by omega),hb]
      repeat' split
      all_goals
        first
        | apply (spec_ok ..).mpr
          refine ⟨h,?_⟩
          intro _ hn
          change sizeDigit bs.val[i.val]! at hn
          rw [eq] at hn
          rcases hn with ⟨lo,hi'⟩ | same <;> contradiction
        | exact advance _ _ _ i h hi (le_trans fit bs.property) (by
            rw [eq]
            first | exact Or.inr (by assumption) | exact Or.inl ⟨by assumption,by assumption⟩)
    next no =>
      rw [spec_ok]
      exact ⟨h,fun le => False.elim (no le)⟩
  · rintro k ⟨⟨_,le,prior⟩,stop⟩
    constructor
    · rintro rfl j hj
      exact prior j (Nat.zero_le _) hj
    · intro all
      exact UScalar.eq_of_val_eq (le.eq_of_not_lt fun lt => stop lt (all k.val lt))

def radix (b : U8) : Bool :=
  match b with
  | 100#uscalar | 68#uscalar | 104#uscalar | 72#uscalar
  | 98#uscalar | 66#uscalar | 111#uscalar | 79#uscalar => true
  | _ => false

def signedFlag (b : U8) : Bool :=
  match b with
  | 115#uscalar | 83#uscalar => true
  | _ => false

def prefixGrammar (bs : Slice U8) :=
  let n := bs.val.length
  let pos := n - 2
  let q := if signedFlag bs.val[pos]! then pos-1 else pos
  2 ≤ n ∧ radix bs.val[n-1]! = true ∧
    (signedFlag bs.val[pos]! = true → 0 < pos) ∧ bs.val[q]! = 39#u8 ∧
    ∀ j < q, sizeDigit bs.val[j]!

theorem prefix_exact (bs : Slice U8) :
    rtl.base_prefix bs ⦃ okBit => okBit = true ↔ prefixGrammar bs ⦄ := by
  simp only [rtl.base_prefix,prefixGrammar]
  split
  next short =>
    have h : bs.val.length < 2 := by scalar_tac
    rw [spec_ok]
    simp [Nat.not_le_of_lt h]
  next other =>
    have long : 2 ≤ bs.val.length := by scalar_tac
    apply spec_bind (UScalar.sub_spec (x := bs.len) (y := 1#usize) (by scalar_tac))
    intro n hn
    have en : n.val = bs.val.length - 1 := by scalar_tac
    apply spec_bind (Slice.index_usize_spec bs n (by scalar_tac))
    intro b hb
    have eb : bs.val[bs.val.length-1]! = b := by rw [← en,getElem!_pos bs.val _ (by omega),hb]
    apply spec_bind (Pₘ := fun r => r = radix b)
    · unfold radix
      split <;> simp [spec_ok]
    intro v hv
    rw [hv,eb]
    cases h : radix b
    · simp [spec_ok]
    simp only [ite_true,long,true_and]
    apply spec_bind (UScalar.sub_spec (x := bs.len) (y := 2#usize) (by scalar_tac))
    intro pos hp
    have ep : pos.val = bs.val.length - 2 := by scalar_tac
    apply spec_bind (Slice.index_usize_spec bs pos (by scalar_tac))
    intro sign hs
    have es : bs.val[pos.val]! = sign := by rw [getElem!_pos bs.val _ (by omega),hs]
    apply spec_bind (Pₘ := fun r => r = signedFlag sign)
    · unfold signedFlag
      split <;> simp [spec_ok]
    intro z hz
    simp only [hz,← ep,es]
    cases h : signedFlag sign
    · simp only [Bool.false_eq_true,ite_false,false_implies,true_and]
      split
      next missing => simp only [spec_ok,Bool.false_eq_true]; grind
      next quote =>
        apply spec_bind (digit_scan bs pos (by omega))
        intro k exactK
        rw [spec_ok]
        simp only [decide_eq_true_eq,exactK]
        grind
    · simp only [ite_true,true_implies]
      split
      next zero =>
        have eq : pos.val = 0 := by scalar_tac
        simp [spec_ok,eq]
      next nz =>
        have enough : 0 < pos.val := by scalar_tac
        apply spec_bind (UScalar.sub_spec (x := pos) (y := 1#usize) (by scalar_tac))
        intro q hq
        have eq : q.val = pos.val-1 := by scalar_tac
        apply spec_bind (Slice.index_usize_spec bs q (by scalar_tac))
        intro a ha
        have read : bs.val[pos.val-1]! = a := by rw [← eq,getElem!_pos bs.val _ (by omega),ha]
        rw [read]
        split
        next missing => simp only [spec_ok,Bool.false_eq_true]; grind
        next quote =>
          apply spec_bind (digit_scan bs q (by omega))
          intro k exactK
          rw [spec_ok]
          simp only [decide_eq_true_eq,exactK,eq,enough,true_and]
          grind

#print axioms digit_scan
#print axioms prefix_exact

end CandidateRadix
