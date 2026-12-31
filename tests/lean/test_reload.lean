import test_restart

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Reload
open alloc.vec Restart

-- No successful-insertion hypothesis. Each Result is preserved,
-- including failures and divergence in any individual insertion.
def loadRows (s : rup.Checker) : List (Vec I32) → Result rup.Checker
  | [] => ok s
  | r :: rs => do
    let next ← rup.Checker.insert s r.deref
    loadRows next rs

theorem result_value {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m <;> simp_all

theorem load_suffix (base : Slice (Vec I32)) (s : rup.Checker) (i : Usize) :
    rup.Checker.restart_loop s base i = loadRows s (base.val.drop i.val) := by
  suffices ∀ k : Nat, base.val.length - i.val = k →
      rup.Checker.restart_loop s base i = loadRows s (base.val.drop i.val) from
    this _ rfl
  intro k
  induction k generalizing s i with
  | zero =>
    intro count
    have stop : ¬i < base.len := by
      change ¬ i.val < base.val.length
      omega
    rw [rup.Checker.restart_loop,loop.eq_1]
    simp only [rup.Checker.restart_loop.body,ite_eq_right stop,bind_ok]
    rw [List.drop_eq_nil_of_le (by omega),loadRows]
  | succ k ih =>
    intro count
    have lt : i.val < base.val.length := by omega
    have more : i < base.len := lt
    obtain ⟨r,read,rfl'⟩ := result_value (Slice.index_usize_spec base i lt)
    obtain ⟨j,step,eq⟩ := result_value
      (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change j.val = i.val + 1 at eq
    rw [List.drop_eq_getElem_cons lt,loadRows,rup.Checker.restart_loop,loop.eq_1]
    simp only [rup.Checker.restart_loop.body,ite_eq_left more,read,rfl',bind_ok,
      Std.bind_assoc,step]
    congr 1
    funext t
    rw [← eq]
    exact ih t j (by omega)

theorem loaded (s : rup.Checker) (rows : Slice (Vec I32)) :
    rup.Checker.restart_loop s rows 0#usize = loadRows s rows.val := by
  rw [load_suffix]
  rfl

theorem batches (s : rup.Checker) (xs ys : List (Vec I32)) :
    loadRows s (xs ++ ys) = Std.bind (loadRows s xs) (fun t => loadRows t ys) := by
  induction xs generalizing s with
  | nil => simp only [List.nil_append,loadRows,bind_ok]
  | cons r rs ih =>
    simp only [List.cons_append,loadRows,Std.bind_assoc,ih]

-- Factor the generated nonempty restart into exactly the same
-- reset as for an empty input followed by every row, in order.
theorem reset_load (s : rup.Checker) (n : Usize) (rows nil : Slice (Vec I32))
    (blank : nil.val = []) :
    rup.Checker.restart s n rows =
      Std.bind (rup.Checker.restart s n nil) (fun t => loadRows t rows.val) := by
  simp only [rup.Checker.restart,loaded,blank,loadRows,Std.bind_assoc,bind_ok]

def replay (s : rup.Checker) : List (Slice I32) → Result (List Bool × rup.Checker)
  | [] => ok ([],s)
  | r :: rs => do
    let (accepted,t) ← rup.Checker.implies s r
    let u ← if accepted then rup.Checker.insert t r else ok t
    let (tail,last) ← replay u rs
    ok (accepted :: tail,last)

theorem check_rows (s : rup.Checker) (rs : List (Slice I32)) :
    queries s rs = replay s rs := by
  induction rs generalizing s with
  | nil => simp only [queries,replay]
  | cons r rs ih =>
    simp only [queries,replay,rup.Checker.step,Std.bind_assoc]
    congr 1
    funext result
    rcases result with ⟨flag,t⟩
    cases flag <;> simp [bind_ok,Std.bind_assoc,ih]

theorem session (old : rup.Checker) (n : Usize) (rows nil : Slice (Vec I32))
    (blank : nil.val = []) (fit : 2*n.val+2 ≤ Usize.max) (rs : List (Slice I32)) :
    ∃ initial, clean (2*n.val+2) initial ∧
      Std.bind (rup.Checker.restart old n rows) (fun t => queries t rs) =
      Std.bind (loadRows initial rows.val) (fun t => replay t rs) := by
  obtain ⟨initial,ok0,inv⟩ := result_value (empty_restart old n nil fit blank)
  exact ⟨initial,inv,by simp only [reset_load old n rows nil blank,ok0,bind_ok,check_rows]⟩

def legal (s : rup.Checker) (l : I32) : Bool :=
  decide (l ≠ 0#i32 ∧ (magnitude l).val < s.assigned.val.length / 2)

-- Closing a formula does not make an invalid inference well-formed.
theorem closed_scan (s : rup.Checker) (row : Slice I32) (closed : s.closed = true)
    (i : Usize) :
    rup.Checker.implies_loop0 s row i =
      ok ((row.val.drop i.val).all (legal s),s) := by
  suffices ∀ n : Nat, row.val.length - i.val = n →
      rup.Checker.implies_loop0 s row i =
        ok ((row.val.drop i.val).all (legal s),s) from this _ rfl
  intro n
  induction n generalizing i with
  | zero =>
    intro h
    have stop : ¬ i < row.len := by change ¬ i.val < row.val.length; omega
    rw [rup.Checker.implies_loop0,loop.eq_1,List.drop_eq_nil_of_le (by omega)]
    simp only [rup.Checker.implies_loop0.body,ite_eq_right stop,closed,ite_true,bind_ok,List.all_nil]
  | succ n ih =>
    intro h
    have lt : i.val < row.val.length := by omega
    have more : i < row.len := lt
    obtain ⟨l,read,id⟩ := result_value (Slice.index_usize_spec row i lt)
    rw [rup.Checker.implies_loop0,loop.eq_1,List.drop_eq_getElem_cons lt,List.all_cons]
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
    have recStep := ih j (by omega)
    simp only [rup.Checker.implies_loop0,rup.Checker.implies_loop0.body,
      unsigned_abs_correct,lift,bind_ok,divide] at recStep
    exact recStep

theorem closed_step (s : rup.Checker) (row : Slice I32) (closed : s.closed = true) :
    rup.Checker.step s row = ok (row.val.all (legal s),s) := by
  have ready : rup.Checker.implies s row = ok (row.val.all (legal s),s) :=
    closed_scan s row closed 0#usize
  simp only [rup.Checker.step,ready,bind_ok]
  cases row.val.all (legal s) <;> simp [rup.Checker.insert,closed,bind_ok]

theorem closed_queries (s : rup.Checker) (rs : List (Slice I32)) (closed : s.closed = true) :
    queries s rs = ok (rs.map (fun r => r.val.all (legal s)),s) := by
  induction rs with
  | nil => simp [queries]
  | cons r rs ih => simp [queries,closed_step s r closed,ih,bind_ok]

#print axioms result_value
#print axioms load_suffix
#print axioms loaded
#print axioms batches
#print axioms reset_load
#print axioms check_rows
#print axioms session
#print axioms closed_scan
#print axioms closed_step
#print axioms closed_queries

end Reload
