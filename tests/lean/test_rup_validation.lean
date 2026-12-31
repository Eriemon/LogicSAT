import test_query_chain

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace RupValidation
open Restart Reload QueryChain Rewind Retention Rollback Incremental Analysis Propagation Reachable Chain SearchChain alloc.vec

-- Validation precedes both the closed shortcut and all speculative
-- assignments. Retain the entire continuation, including errors.
theorem validate_suffix (s : rup.Checker) (row : Slice I32) (i : Usize)
    (inside : i.val ≤ row.val.length) :
    rup.Checker.implies_loop0 s row i =
      if (row.val.drop i.val).all (legal s) then rup.Checker.implies_loop0 s row row.len
      else ok (false,s) := by
  suffices ∀ n : Nat, row.val.length - i.val = n →
      rup.Checker.implies_loop0 s row i =
        if (row.val.drop i.val).all (legal s) then rup.Checker.implies_loop0 s row row.len
        else ok (false,s) from this _ rfl
  intro n
  induction n generalizing i with
  | zero =>
    intro count
    have same : i = row.len := UScalar.eq_of_val_eq (by change i.val = row.val.length; omega)
    rw [List.drop_eq_nil_of_le (by omega),List.all_nil,ite_eq_left rfl,same]
  | succ n ih =>
    intro h
    have lt : i.val < row.val.length := by omega
    have more : i < row.len := lt
    obtain ⟨l,read,id⟩ := result_value (Slice.index_usize_spec row i lt)
    rw [List.drop_eq_getElem_cons lt,List.all_cons]
    conv => lhs; rw [rup.Checker.implies_loop0,loop.eq_1]
    simp only [rup.Checker.implies_loop0.body,ite_eq_left more,read,bind_ok,← id]
    by_cases zero : l = 0#i32
    · simp [zero,legal,bind_ok]
    obtain ⟨m,divide,half⟩ :=
      (UScalar.div_spec (x := s.assigned.len) (y := 2#usize) (by scalar_tac))
    change m.val = s.assigned.val.length / 2 at half
    simp only [ite_eq_right zero,unsigned_abs_correct,lift,bind_ok,divide]
    by_cases outside : index (magnitude l) ≥ m
    · have no : ¬ (magnitude l).val < s.assigned.val.length / 2 := by
        change m.val ≤ (UScalar.cast .Usize (magnitude l)).val at outside
        rw [U32.cast_Usize_val_eq] at outside
        omega
      simp [legal,no,show UScalar.cast .Usize (magnitude l) ≥ m from outside,bind_ok]
    have yes : (magnitude l).val < s.assigned.val.length / 2 := by
      change ¬ m.val ≤ (UScalar.cast .Usize (magnitude l)).val at outside
      rw [U32.cast_Usize_val_eq] at outside
      omega
    obtain ⟨j,step,eq⟩ := result_value
      (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at eq
    simp only [ite_eq_right outside,step,bind_ok]
    have active : legal s l = true := by simp [legal,zero,yes]
    rw [active,Bool.true_and,← eq]
    have recStep := ih j (by omega) (by omega)
    simpa only [rup.Checker.implies_loop0,rup.Checker.implies_loop0.body,
      unsigned_abs_correct,lift,bind_ok,divide] using recStep

theorem invalid (s : rup.Checker) (row : Slice I32) (bad : row.val.all (legal s) = false) :
    rup.Checker.step s row = ok (false,s) := by
  have reject : rup.Checker.implies s row = ok (false,s) := by
    rw [rup.Checker.implies,validate_suffix s row 0#usize (by simp)]
    change (if row.val.all (legal s) then _ else _) = _
    rw [bad,ite_eq_right (by decide)]
  rw [rup.Checker.step,reject,bind_ok]
  rfl

theorem rejected_prefix (s : rup.Checker) (bad rest : List (Slice I32))
    (invalidRows : ∀ row ∈ bad, row.val.all (legal s) = false) :
    queries s (bad ++ rest) = (do
      let (answers,t) ← queries s rest
      ok (List.replicate bad.length false ++ answers,t)) := by
  induction bad with
  | nil =>
    simp only [List.nil_append,List.length_nil,List.replicate_zero]
    conv => lhs; rw [← Std.bind_pure (queries s rest)]
    congr 1
  | cons x xs ih =>
    have no := invalid s x (invalidRows x (by simp))
    rw [List.cons_append,queries,no,bind_ok]
    have tail := ih (fun r mem => invalidRows r (by simp [mem]))
    change Std.bind (queries s (xs ++ rest))
      (fun p => ok (false :: p.1,p.2)) = _
    rw [tail,Std.bind_assoc]
    simp only [List.length_cons,List.replicate_succ,List.cons_append]
    congr 1
    funext p
    cases p
    simp [bind_ok]

-- Validation is a guard on the real continuation, not an oracle for it.
def checked (s : rup.Checker) (r : Slice I32) :=
  if r.val.all (legal s) then rup.Checker.implies_loop0 s r r.len
  else ok (false,s)

theorem validation_exact (s : rup.Checker) (r : Slice I32) :
    rup.Checker.implies s r = checked s r := by
  rw [rup.Checker.implies,validate_suffix s r 0#usize (by simp)]
  rfl

def checkMany (s : rup.Checker) : List (Slice I32) → Result (List Bool × rup.Checker)
  | [] => ok ([],s)
  | r :: rs => do
    let (accepted,t) ← checked s r
    let u ← if accepted then rup.Checker.insert t r else ok t
    let (tail,last) ← checkMany u rs
    ok (accepted :: tail,last)

theorem checked_queries (s : rup.Checker) (rs : List (Slice I32)) :
    queries s rs = checkMany s rs := by
  rw [check_rows]
  induction rs generalizing s with
  | nil => rw [Reload.replay,checkMany]
  | cons r rs ih =>
    rw [Reload.replay,checkMany,validation_exact]
    congr 1
    funext p
    cases p
    simp only [ih]

theorem checked_restart (s : rup.Checker) (n : Usize) (base nil : Slice (Vec I32))
    (blank : nil.val = []) (fit : 2*n.val+2 ≤ Usize.max) (rs : List (Slice I32)) :
    ∃ fresh, clean (2*n.val+2) fresh ∧
      Std.bind (rup.Checker.restart s n base) (fun t => queries t rs) =
      Std.bind (loadRows fresh base.val) (fun t => checkMany t rs) := by
  obtain ⟨fresh,run,ok0⟩ := result_value (empty_restart s n nil fit blank)
  exact ⟨fresh,ok0,by simp only [reset_load s n base nil blank,run,bind_ok,checked_queries]⟩

-- Decisions are retained only up to the first failed comparison.
-- Give the exact return level of the extracted keep operation,
-- including a mismatch followed by apparently matching requests.
open CDCLSource

def retained (k : Usize) : List Request → Usize
  | [] => k
  | r :: rs =>
    match keepSpec k r.lit r.old r.level r.implied with
    | none => k
    | some j => retained j rs

theorem retained_value (k : Usize) (rs : List Request) :
    CDCLSource.scan k rs = ok (retained k rs) := by
  induction rs generalizing k with
  | nil => rw [CDCLSource.scan,retained]
  | cons a rest ih =>
    obtain ⟨_,call,rfl⟩ := result_value (keep_exact k a.lit a.old a.level a.implied)
    rw [CDCLSource.scan,retained,call,bind_ok]
    cases keepSpec k a.lit a.old a.level a.implied with
    | none => rfl
    | some j => exact ih j

theorem actual_level {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (units : Slice I32) (valid : Legal s.cause.val.length units) :
    let k := retained 0#usize (units.val.map (request s.values.slice s.level.slice s.cause.slice))
    reuse ops s units ⦃ out => out.1 = k ∧ out.2.depth = k ∧
      Steps ops base db out.2 (shortened k.val tr) ∧
      (s.depth > k → out.2.consumed.val = out.2.log.val.length) ⦄ := by
  obtain ⟨v,h⟩ := closure run
  obtain ⟨_,sv,sc,sl,_⟩ := h.2.1
  have span : within units s.values.slice s.level.slice s.cause.slice := by
    intro l mem
    have ok := (valid l mem).2
    exact ⟨show (variableOf l).val < s.values.val.length by omega,
      show (variableOf l).val < s.level.val.length by omega,ok⟩
  have correct : reuse ops s units ⦃ out =>
      out.1 = retained 0#usize (units.val.map
        (request s.values.slice s.level.slice s.cause.slice)) ⦄ := by
    unfold reuse
    apply spec_bind (retained_exact _ _ _ _ span)
    rintro k ⟨computed,covered⟩
    rw [retained_value] at computed
    have chosen := (Result.ok_injective computed).symm
    split
    next drop =>
      apply spec_bind (rewind_steps run k (le_of_lt drop))
      intro _ _
      exact (spec_ok ..).mpr chosen
    next =>
      apply spec_bind (Pₘ := fun t => t = s)
      · exact (spec_ok ..).mpr rfl
      intro t _
      exact (spec_ok ..).mpr chosen
  apply spec_mono (spec_and (reuse_steps run units valid) correct)
  rintro out ⟨⟨past,_,depth,_,drain⟩,eq⟩
  exact ⟨eq,depth.trans eq,by rw [← eq]; exact past,by rw [← eq]; exact drain⟩

#print axioms validate_suffix
#print axioms invalid
#print axioms rejected_prefix
#print axioms validation_exact
#print axioms checked_queries
#print axioms checked_restart
#print axioms retained_value
#print axioms actual_level

end RupValidation
