import test_rollback

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Closure
open Rollback Incremental Analysis Chain Reachable SearchChain Translation Propagation

-- The compact offsets array has one end sentinel. Appending a row
-- changes neither the two old bounds nor any of the old slice contents.
theorem append_layout {before after : sat.Rows I32} {db : DB}
    (rows : aligned before db) (ls : List I32) (lo hi : Usize)
    (tip : before.offsets.val[db.size]? = some lo)
    (start : lo.val = before.data.val.length)
    (stop : hi.val = before.data.val.length + ls.length)
    (offsets : after.offsets.val = before.offsets.val ++ [hi])
    (data : after.data.val = before.data.val ++ ls) :
    aligned after (db.push (ls.map IScalar.val)) := by
  have len := rows.1
  refine ⟨by simp [offsets,len], ?_⟩
  intro id c hit
  rw [Array.getElem?_push] at hit
  split at hit
  next eq =>
    cases hit
    refine ⟨ls,⟨lo,hi,?_,?_,?_,?_,?_⟩,.refl _⟩
    · rw [offsets,eq,List.getElem?_append_left (by omega),tip]
    · rw [offsets,eq,← len,List.getElem?_append_right (by omega)]
      simp
    · omega
    · simp [data,stop]
    · simp [List.slice,data,stop,start]
  next =>
    obtain ⟨xs,⟨l,h,left,right,ord,bound,rfl⟩,perm⟩ := rows.2 id c hit
    have small := (List.getElem?_eq_some_iff.mp right).choose
    refine ⟨_,⟨l,h,?_,?_,ord,?_,?_⟩,perm⟩
    · rw [offsets,List.getElem?_append_left (by omega),left]
    · rw [offsets,List.getElem?_append_left small,right]
    · rw [data,List.length_append]
      omega
    · unfold List.slice
      rw [data,List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]

-- Recover the abstract publication step from the physical append.
-- The verifier still checks all links and the learned clause.
theorem publish {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (after : sat.Rows I32) (ls : List I32) (lo hi : Usize)
    (tip : s.db.offsets.val[db.size]? = some lo)
    (start : lo.val = s.db.data.val.length)
    (stop : hi.val = s.db.data.val.length + ls.length)
    (offsets : after.offsets.val = s.db.offsets.val ++ [hi])
    (data : after.data.val = s.db.data.val ++ ls)
    {top c idx links p prune}
    (checked : accept db top c idx links p prune (ls.map IScalar.val) = true) :
    Steps ops base (db.push (ls.map IScalar.val)) {s with db := after} tr := by
  obtain ⟨_,stable⟩ := closure run
  exact .learn run after (append_layout stable.1.1 ls lo hi tip start stop offsets data) checked

-- Queue reads discharge the nonzero and array-bound obligations from
-- reachability, even after backtracking and learning.
theorem queue_ready {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (pending : s.consumed.val < s.log.val.length) :
    ∃ x l, s.log.val[s.consumed.val]? = some (x : Usize) ∧
      s.values.val[x.val]? = some (l : I32) ∧ l ≠ 0#i32 ∧
      x.val < s.level.val.length ∧ x.val < s.cause.val.length ∧
      (s.consumed + 1#usize : Result Usize) ⦃ next => next.val = s.consumed.val+1 ∧
        Steps ops base db {s with consumed := next} tr ⦄ := by
  obtain ⟨v,h⟩ := closure run
  obtain ⟨trail,sz,cs,ls,_⟩ := h.2.1
  let x := s.log.val[s.consumed.val]
  obtain ⟨l,read,nz⟩ := trail.2.2 x (List.getElem_mem pending)
  have small := (List.getElem?_eq_some_iff.mp read).choose
  have lim : s.log.val.length ≤ Usize.max := s.log.property
  refine ⟨x,l,List.getElem?_eq_getElem pending,read,nz,by omega,by omega,?_⟩
  apply spec_mono (UScalar.add_spec (x := s.consumed) (y := 1#usize) (by scalar_tac))
  intro next eq
  change next.val = s.consumed.val+1 at eq
  exact ⟨eq,.consume run next (show s.consumed.val ≤ next.val by omega) (by omega)⟩

theorem reachable_models {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x)) :
    (models v db ↔ models v base) ∧ s.depth.val = (choices tr).length ∧
    (∃ values, CompleteSlots s values ∧
      (∀ i : Nat, s.values.val[i]? = some 0#i32 → values[i]? = some default) ∧
      (models v base → (∀ x ∈ choices tr, v x) → respects v values)) := by
  obtain ⟨values,h⟩ := closure run
  obtain ⟨same,dep,empty,sound⟩ := execution_safe h.1.2.2 v coherent
  refine ⟨same,h.2.2.trans dep,values,h.2.1,?_,sound⟩
  intro i hit
  obtain ⟨e,read,lit⟩ := (h.2.1.2.2.2.2 i _ hit).1
  exact read.trans (congrArg some (empty i e read lit))

def encode : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, v => Nat.bit (v 0) (encode n (fun j => v (j+1)))

theorem bit_at (n i : Nat) (v : Nat → Bool) (lt : i < n) :
    (encode n v).testBit i = v i := by
  induction n generalizing i v with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i =>
      rw [encode,Nat.testBit_bit_succ]
      exact ih i (fun j => v (j+1)) (by omega)

def assignment (n : Nat) (v : Nat → Bool) : List Int :=
  (List.range n).map fun i =>
    let x := Int.ofNat (i+1)
    if v i then x else -x

def solutions (n : Nat) (db : Table) :=
  ((List.range (2^n)).map (modelOf n)).filter (matchesFormula db)

theorem exhaustive {n : Nat} {db : Table} {m : List Int} :
    m ∈ solutions n db ↔
      (∃ v, m = assignment n v) ∧ ∀ c ∈ db, ∃ l ∈ c, l ∈ m := by
  simp only [solutions,List.mem_filter,matchesFormula,List.all_eq_true,List.any_eq_true,
    List.contains_iff_mem,List.mem_map,List.mem_range]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨x.testBit,rfl⟩
  · rintro ⟨v,rfl⟩
    refine ⟨encode n v % 2^n,Nat.mod_lt _ (by positivity),?_⟩
    apply List.map_congr_left
    intro i mem
    have lt := List.mem_range.mp mem
    simp [Nat.testBit_mod_two_pow,lt,bit_at n i v lt]

theorem answer_total {n code : Nat} {db : Table} {units m : List Int} {answer : Int}
    (pass : validAnswer (solutions n db) units code m answer = true) :
    (answer = 1 ∧ code = 1 ∧ (∃ v, m = assignment n v) ∧
      (∀ c ∈ db, ∃ l ∈ c, l ∈ m) ∧ (∀ x ∈ units, x ∈ m)) ∨
    (answer = 0 ∧ (code = 2 ∨ code = 3) ∧ ∀ v,
      (∀ c ∈ db, ∃ l ∈ c, l ∈ assignment n v) →
      ¬∀ x ∈ units, x ∈ assignment n v) := by
  rcases answer_sound pass with ⟨a,b,mem,u⟩ | ⟨a,b,no⟩
  · obtain ⟨word,sat⟩ := exhaustive.mp mem
    exact .inl ⟨a,b,word,sat,u⟩
  · exact .inr ⟨a,b,fun v sat u => no ⟨_,exhaustive.mpr ⟨⟨v,rfl⟩,sat⟩,u⟩⟩

#print axioms append_layout
#print axioms publish
#print axioms queue_ready
#print axioms reachable_models
#print axioms bit_at
#print axioms exhaustive
#print axioms answer_total

end Closure
