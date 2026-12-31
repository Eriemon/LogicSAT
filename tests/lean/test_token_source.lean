import test_token_stream

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace TokenSource
open Translation Lexical TokenStream

theorem success {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ a, m = ok a ∧ p a := by
  cases m <;> simp_all

def extension (s : Slice U8) (n : Usize) : Result Usize :=
  if 39#u8 ∈ s.val.take n.val then rtl.digit_tail s n else ok n

-- The code scans only the protected prefix. Its length is established
-- by protected_len, even when the token reaches the end of the line.
theorem find_quote (s : Slice U8) (n : Usize) (valid : n.val ≤ s.val.length) :
    rtl.token_end_loop0 s n 0#usize = extension s n := by
  suffices h : rtl.token_end_loop0 s n 0#usize ⦃ last => extension s n = ok last ⦄ by
    obtain ⟨last,call,spec⟩ := success h
    exact call.trans spec.symm
  unfold rtl.token_end_loop0
  apply loop.spec_decr_nat (fun i => n.val - i.val)
    (fun i => i.val ≤ n.val ∧ 39#u8 ∉ s.val.take i.val)
  · rintro i ⟨le,none⟩
    simp only [rtl.token_end_loop0.body]
    split
    next inside =>
      have lt : i.val < n.val := inside
      have atByte : i.val < s.val.length := by omega
      apply spec_bind (Slice.index_usize_spec s i atByte)
      intro x read
      split
      next mark =>
        have present : 39#u8 ∈ s.val.take n.val := by
          have ok : i.val < (s.val.take n.val).length := by rw [List.length_take]; omega
          have mem := List.getElem_mem (l := s.val.take n.val) ok
          rw [List.getElem_take,← read,mark] at mem
          exact mem
        obtain ⟨last,call,_⟩ := success (digits s n valid)
        rw [call,bind_ok,spec_ok]
        exact show extension s n = ok last by rw [extension,ite_eq_left present,call]
      next other =>
        apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro j inc
        have step : j.val = i.val+1 := by simpa using inc
        apply (spec_ok ..).mpr
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [step,List.take_succ_eq_append_getElem atByte,List.mem_append,List.mem_singleton]
        exact fun h => h.elim none (fun hit => other (read.trans hit.symm))
    next stop =>
      have eq : i.val = n.val := le_antisymm le (le_of_not_gt stop)
      rw [eq] at none
      apply (spec_ok ..).mpr
      exact show extension s n = ok n by rw [extension,ite_eq_right none]
  · simp

-- Charon duplicated the loop for quote and escaped-name branches.
theorem second_loop (s : Slice U8) (n : Usize) (valid : n.val ≤ s.val.length) :
    rtl.token_end_loop1 s n 0#usize = extension s n := by
  rw [← find_quote s n valid]
  rfl

theorem nonempty (s : Slice U8) (pos : 1 ≤ s.val.length) :
    rtl.token_end s = TokenStream.step s := by
  have ne : s.len ≠ 0#usize := by
    intro h
    have := congrArg UScalar.val h
    change s.val.length = 0 at this
    omega
  obtain ⟨c,read,atC⟩ := success (Slice.index_usize_spec s 0#usize (by scalar_tac))
  have first : s.val[0]! = c := by
    rw [getElem!_pos s.val 0 pos]
    simpa using atC.symm
  simp only [rtl.token_end,TokenStream.step,ite_eq_right ne,read,bind_ok,first]
  by_cases ascii : c > 127#u8
  · simp [ascii]
  simp only [ite_eq_right ascii]
  by_cases guard : startsProtected c
  · obtain ⟨result,run,proof⟩ := success (protected_exact s)
    rw [ite_eq_left guard]
    rcases guard with rfl | rfl
    all_goals
      cases result with
      | none => simp [run,bind_ok]
      | some n =>
        have bound := (protected_size proof).2
        simp [run,bind_ok,find_quote s n bound,second_loop s n bound,extension]
        split <;> simp [bind_ok]
  · have left : c ≠ 34#u8 := fun h => guard (.inl h)
    have right : c ≠ 92#u8 := fun h => guard (.inr h)
    simp only [ite_eq_right guard,ite_eq_right left,ite_eq_right right]
    obtain ⟨b,run,_⟩ := success (basic_exact c)
    cases b <;> by_cases ap : c = 39#u8 <;> by_cases dollar : c = 36#u8 <;>
      simp [run,bind_ok,ap,dollar]

theorem source_correct (s : Slice U8) (pos : 1 ≤ s.val.length) :
    rtl.token_end s ⦃ Correct s ⦄ := by
  rw [nonempty s pos]
  exact step_correct s pos

theorem empty (s : Slice U8) (nil : s.val = []) : rtl.token_end s = ok none := by
  have zero : s.len = 0#usize := UScalar.eq_of_val_eq (by change s.val.length = 0; simp [nil])
  rw [rtl.token_end,ite_eq_left zero]

-- Use the translated byte scanner at every successive unconsumed
-- suffix. No assumption about a supplied list of token boundaries.
def consume : Nat → Slice U8 → Result (Option (List (List U8)))
  | 0, s => ok (if s.val.isEmpty then some [] else none)
  | k+1, s => do
    if s.val.isEmpty then ok (some [])
    else
      let r ← rtl.token_end s
      match r with
      | none => ok none
      | some n =>
        let tail ← consume k (suffix s n.val)
        ok (tail.map (s.val.take n.val :: ·))

theorem stream_eq (fuel : Nat) (s : Slice U8) :
    consume fuel s = splitBytes fuel s := by
  induction fuel generalizing s with
  | zero => rw [consume,splitBytes]
  | succ k ih =>
    rw [consume,splitBytes]
    split
    next => rfl
    next more =>
      have pos : 1 ≤ s.val.length := by
        by_contra bad
        have nil : s.val = [] := List.length_eq_zero_iff.mp (by omega)
        simp [nil] at more
      rw [nonempty s pos]
      congr 1
      funext r
      cases r with
      | none => rfl
      | some n => exact congrArg (fun m => Std.bind m (fun tail : Option (List (List U8)) =>
          ok (tail.map (s.val.take n.val :: ·)))) (ih (suffix s n.val))

theorem source_stream (s : Slice U8) :
    consume s.val.length s ⦃ out => Scans s out ∧
      ∀ pieces, out = some pieces → pieces.flatten = s.val ∧ ∀ p ∈ pieces, p ≠ [] ⦄ := by
  rw [stream_eq]
  apply spec_mono (stream_exact s s.val.length le_rfl)
  intro out scan
  exact ⟨scan,lossless scan⟩

#print axioms success
#print axioms find_quote
#print axioms second_loop
#print axioms nonempty
#print axioms source_correct
#print axioms empty
#print axioms stream_eq
#print axioms source_stream

end TokenSource
