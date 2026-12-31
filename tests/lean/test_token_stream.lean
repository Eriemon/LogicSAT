import test_lexer

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace TokenStream
open Translation Lexical

-- Byte step at a token boundary. Surrounding whitespace, token joining
-- and conversion to a Rust UTF-8 slice are distinct obligations.
def startsProtected (c : U8) := c = 34#u8 ∨ c = 92#u8
instance (c : U8) : Decidable (startsProtected c) := by unfold startsProtected; infer_instance

def step (bs : Slice U8) : Result (Option Usize) := do
  let head := bs.val[0]!
  if head > 127#u8 then ok none
  else if startsProtected head then
    let r ← rtl.protected_len bs
    match r with
    | none => ok none
    | some n =>
      if 39#u8 ∈ bs.val.take n.val then
        let last ← rtl.digit_tail bs n
        ok (some last)
      else ok (some n)
  else
    let basic ← rtl.atom_byte head
    if basic || head == 39#u8 || head == 36#u8 then
      let last ← rtl.atom_end bs
      ok (some last)
    else
      let last ← rtl.operator_len bs
      ok (some last)

def Extends (bs : Slice U8) (n last : Usize) :=
  (quoted bs n.val ∧ First n.val bs.val.length (fun j => digit bs.val[j]!) last)
  ∨ (¬quoted bs n.val ∧ last = n)

def Boundary (bs : Slice U8) (n : Usize) :=
  let c := bs.val[0]!
  c ≤ 127#u8 ∧
  ((startsProtected c ∧ ∃ k, tokenResult bs (some k) ∧ Extends bs k n) ∨
   (¬startsProtected c ∧ atom c ∧
      ∃ k, First 0 bs.val.length (fun j => atom bs.val[j]!) k ∧ Extends bs k n) ∨
   (¬startsProtected c ∧ ¬atom c ∧ width bs n))

def Correct (bs : Slice U8) : Option Usize → Prop
  | none => bs.val[0]! > 127#u8 ∨ (startsProtected bs.val[0]! ∧ tokenResult bs none)
  | some n => 0 < n.val ∧ n.val ≤ bs.val.length ∧ Boundary bs n

theorem extent (bs : Slice U8) (a b : Usize) (ext : Extends bs a b) :
    a.val ≤ b.val := by
  rcases ext with ⟨_,h⟩ | ⟨_,rfl⟩
  · exact h.1.1
  · exact le_rfl

theorem protected_size {bs : Slice U8} {n : Usize}
    (h : tokenResult bs (some n)) : 0 < n.val ∧ n.val ≤ bs.val.length := by
  unfold tokenResult at h
  split at h
  · contradiction
  split at h
  · obtain ⟨k,id,rest⟩ := h
    cases id
    exact ⟨rest.1.1,rest.1.2.1⟩
  split at h
  · obtain ⟨k,first,tail⟩ := h
    have := first.1.2.1
    split at tail
    · contradiction
    obtain ⟨m,id,last⟩ := tail
    cases id
    omega
  contradiction

theorem step_correct (bs : Slice U8) (nonempty : 1 ≤ bs.val.length) :
    step bs ⦃ Correct bs ⦄ := by
  unfold step
  dsimp only
  split
  next nonascii => exact (spec_ok ..).mpr (.inl nonascii)
  next ascii =>
    have low := le_of_not_gt ascii
    split
    next protect =>
      apply spec_bind (protected_exact bs)
      intro result spec
      cases result with
      | none => exact (spec_ok ..).mpr (.inr ⟨protect,spec⟩)
      | some n =>
        obtain ⟨positive,fit⟩ := protected_size spec
        dsimp only
        split
        next based =>
          apply spec_bind (digits bs n fit)
          intro last scan
          exact (spec_ok ..).mpr ⟨lt_of_lt_of_le positive scan.1.1,scan.1.2.1,low,
            .inl ⟨protect,n,spec,.inl ⟨based,scan⟩⟩⟩
        next plain =>
          exact (spec_ok ..).mpr ⟨positive,fit,low,.inl ⟨protect,n,spec,.inr ⟨plain,rfl⟩⟩⟩
    next ordinary =>
      apply spec_bind (basic_exact _)
      intro b char
      have test : (b || bs.val[0]! == 39#u8 || bs.val[0]! == 36#u8) = true ↔
          atom bs.val[0]! := by simp [char,atom,or_assoc]
      split
      next word =>
        have initial := test.mp word
        apply spec_bind (token_boundary bs)
        rintro last ⟨fit,k,scan,ext⟩
        have pos : 0 < k.val := by
          by_contra nope
          have zero : k.val = 0 := by omega
          have bad := scan.2 (by omega)
          rw [zero] at bad
          exact bad initial
        exact (spec_ok ..).mpr ⟨lt_of_lt_of_le pos (extent bs k last ext),fit,low,
          .inr (.inl ⟨ordinary,initial,k,scan,ext⟩)⟩
      next op =>
        apply spec_bind (operator_exact bs nonempty)
        rintro n ⟨w,fit⟩
        have pos : 0 < n.val := by
          unfold width at w
          rcases w with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
        exact (spec_ok ..).mpr ⟨pos,fit,low,.inr (.inr ⟨ordinary,fun a => op (test.mpr a),w⟩)⟩

def bytes : (xs : List U8) → Data.ListN.ListN U8 xs.length
  | [] => .nil
  | x :: xs => .cons x (bytes xs)

theorem bytes_val (xs : List U8) : (bytes xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

def suffix (s : Slice U8) (n : Nat) : Slice U8 :=
  ⟨(s.val.drop n).length,bytes (s.val.drop n),by
    have := s.property
    rw [List.length_drop]
    omega⟩

theorem suffix_val (s : Slice U8) (n : Nat) :
    (suffix s n).val = s.val.drop n := bytes_val _

-- This byte decomposition retains whitespace as raw pieces. It runs
-- before string conversion, whitespace filtering and sized-token joining.
def splitBytes : Nat → Slice U8 → Result (Option (List (List U8)))
  | 0, s => ok (if s.val.isEmpty then some [] else none)
  | k+1, s => do
    if s.val.isEmpty then ok (some [])
    else
      let r ← step s
      match r with
      | none => ok none
      | some n =>
        let tail ← splitBytes k (suffix s n.val)
        ok (tail.map (s.val.take n.val :: ·))

inductive Scans : Slice U8 → Option (List (List U8)) → Prop where
  | empty {s} (h : s.val = []) : Scans s (some [])
  | invalid {s} (pos : 1 ≤ s.val.length) (h : Correct s none) : Scans s none
  | next {s n r} (h : Correct s (some n)) (rest : Scans (suffix s n.val) r) :
      Scans s (r.map (s.val.take n.val :: ·))

theorem stream_exact (s : Slice U8) (fuel : Nat) (enough : s.val.length ≤ fuel) :
    splitBytes fuel s ⦃ Scans s ⦄ := by
  induction fuel generalizing s with
  | zero =>
    have empty : s.val = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [splitBytes,empty,List.isEmpty_nil,ite_true,spec_ok]
    exact .empty empty
  | succ k ih =>
    rw [splitBytes]
    split
    next empty =>
      exact (spec_ok ..).mpr (.empty (List.isEmpty_iff.mp empty))
    next more =>
      have pos : 1 ≤ s.val.length := by
        by_contra bad
        have nil : s.val = [] := List.length_eq_zero_iff.mp (by omega)
        simp [nil] at more
      apply spec_bind (step_correct s pos)
      intro r h
      cases r with
      | none => exact (spec_ok ..).mpr (.invalid pos h)
      | some n =>
        have progress := h.1
        have fits : (suffix s n.val).val.length ≤ k := by
          rw [suffix_val,List.length_drop]
          omega
        apply spec_bind (ih _ fits)
        intro tail done
        exact (spec_ok ..).mpr (.next h done)

theorem lossless {s : Slice U8} {result : Option (List (List U8))} (h : Scans s result) :
    ∀ pieces, result = some pieces → pieces.flatten = s.val ∧ ∀ p ∈ pieces, p ≠ [] := by
  induction h with
  | empty h =>
    rintro _ eq
    cases eq
    simp [h]
  | invalid _ _ => intro _ eq; contradiction
  | @next s n r h rest ih =>
    intro pieces eq
    cases r with
    | none => contradiction
    | some xs =>
      obtain ⟨all,positive⟩ := ih xs rfl
      simp only [Option.map_some,Option.some.injEq] at eq
      subst pieces
      refine ⟨by rw [List.flatten_cons,all,suffix_val,List.take_append_drop],?_⟩
      intro p member
      rcases List.mem_cons.mp member with rfl|mem
      · intro bad
        have len := congrArg List.length bad
        rw [List.length_take,List.length_nil] at len
        have := h.1
        have := h.2.1
        omega
      · exact positive p mem

#print axioms extent
#print axioms protected_size
#print axioms step_correct
#print axioms bytes_val
#print axioms suffix_val
#print axioms stream_exact
#print axioms lossless

end TokenStream
