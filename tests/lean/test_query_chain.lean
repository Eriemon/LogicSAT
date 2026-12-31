import test_rewind
import test_closure
import test_reload

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace QueryChain
open CDCLSource SearchChain Propagation Translation Reachable Chain Analysis Incremental Rollback Retention Rewind alloc.vec

-- This time retain the actual rollback equation. Merely recovering
-- existential stability would not justify another Steps constructor.
theorem rewind_steps {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (k : Usize) (le : k ≤ s.depth) :
    sat.Search.rewind ops s k ⦃ out =>
      Steps ops base db out (shortened k.val tr) ∧ out.cause = s.cause ∧
      out.depth = k ∧ out.consumed.val = out.log.val.length ⦄ := by
  obtain ⟨v,h⟩ := closure run
  unfold sat.Search.rewind
  apply spec_bind (exposes _ _ (rollback_ready ops s h.2.1 k))
  rintro ⟨n,t⟩ ⟨⟨shape,eq⟩,call⟩
  have after := rollback_stable ops s base db tr v h k le
  rw [call,spec_ok] at after
  obtain ⟨_,_,consumed⟩ := after
  dsimp only at shape eq
  have small : n.val ≤ t.log.val.length := by
    have bound := undo_le s.level.val s.log.val k s.values.val s.log.val.length
    rw [← eq] at bound
    rw [shape]
    exact bound
  apply spec_bind (Vec.resize_spec core.clone.CloneUsize t.log n 0#usize (by rfl))
  intro log hv
  have clipped : log = clip t.log n.val := by
    apply Vec.ext
    rw [hv,clip_val]
    simp [List.resize,Nat.sub_eq_zero_of_le small]
  rw [clipped]
  apply (spec_ok ..).mpr
  exact ⟨Steps.rewind run k le call,show t.cause = s.cause by rw [shape],
    show t.depth = k by rw [shape],consumed⟩

def Legal (n : Nat) (units : Slice I32) :=
  ∀ l ∈ units.val, l ≠ 0#i32 ∧ (variableOf l).val < n

theorem reuse_steps {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (units : Slice I32) (valid : Legal s.cause.val.length units) :
    reuse ops s units ⦃ out =>
      Steps ops base db out.2 (shortened out.1.val tr) ∧
      out.2.cause = s.cause ∧ out.2.depth = out.1 ∧
      covers 0#usize out.1 (units.val.map (request s.values.slice s.level.slice s.cause.slice)) ∧
      (s.depth > out.1 → out.2.consumed.val = out.2.log.val.length) ⦄ := by
  obtain ⟨v,h⟩ := closure run
  have complete := h.2.1
  obtain ⟨_,sv,sc,sl,_⟩ := complete
  have span : within units s.values.slice s.level.slice s.cause.slice := by
    intro l mem
    have ok := (valid l mem).2
    exact ⟨show (variableOf l).val < s.values.val.length by omega,
      show (variableOf l).val < s.level.val.length by omega,ok⟩
  unfold reuse
  apply spec_bind (retained_exact _ _ _ _ span)
  intro k result
  have le : k ≤ s.depth := by
    by_cases positive : 0 < k.val
    · obtain ⟨a,mem,lvl,equal,_⟩ := result.2.2.2 k.val positive le_rfl
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
      obtain ⟨nz,small⟩ := valid l hl
      have bound := live_level s h l nz (by omega) equal
      change s.level.val[(variableOf l).val]!.val = k.val at lvl
      rw [lvl] at bound
      exact bound
    · exact show k.val ≤ s.depth.val by omega
  split
  next =>
    apply spec_bind (rewind_steps run k le)
    rintro t ⟨steps,causes,depth,consumed⟩
    exact (spec_ok ..).mpr ⟨steps,causes,depth,result.2,fun _ => consumed⟩
  next no =>
    have eq : s.depth = k := le_antisymm (le_of_not_gt no) le
    have short : shortened k.val tr = tr := by
      obtain ⟨same,bound⟩ := shortened_exact h.1.2.2 k.val
      rw [same]
      apply List.filter_eq_self.mpr
      intro e mem
      exact decide_eq_true (by rw [← eq,h.2.2]; exact bound e mem)
    apply spec_bind (Pₘ := fun t => t = s)
    · exact (spec_ok ..).mpr rfl
    intro t same
    subst t
    apply (spec_ok ..).mpr
    exact ⟨by simpa only [short] using run,rfl,eq,result.2,fun drop => (no drop).elim⟩

-- Arbitrary request boundaries, with the original capacity bound
-- checked just once for the complete sequence.
def prefixes {A : Type} (ops : sat.Activity A) (s : sat.Search A) :
    List (Slice I32) → Result (sat.Search A)
  | [] => ok s
  | q :: qs => do
    let (_,t) ← reuse ops s q
    prefixes ops t qs

theorem prefixes_safe {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (qs : List (Slice I32)) (legal : ∀ q ∈ qs, Legal s.cause.val.length q) :
    prefixes ops s qs ⦃ out => out.cause = s.cause ∧
      ∃ next, Steps ops base db out next ∧ ∃ v, Stable out base db next v ⦄ := by
  induction qs generalizing s tr with
  | nil =>
    rw [prefixes,spec_ok]
    exact ⟨rfl,tr,run,closure run⟩
  | cons q qs ih =>
    rw [prefixes]
    apply spec_bind (reuse_steps run q (legal q (by simp)))
    rintro ⟨k,t⟩ ⟨past,eq,_⟩
    change t.cause = s.cause at eq
    apply spec_mono (ih past (by intro a ha; rw [eq]; exact legal a (by simp [ha])))
    rintro out ⟨same,post⟩
    exact ⟨same.trans eq,post⟩

open Reload Restart

-- A quiescent, still open database must not certify contradiction.
theorem drained (s : rup.Checker) (endQ : s.next = s.trail.len) :
    rup.Checker.propagate s = ok (true,s) := by
  rw [rup.Checker.propagate,rup.Checker.propagate_loop,loop.eq_1]
  have no : ¬ s.next < s.trail.len := by rw [endQ]; exact lt_irrefl _
  simp only [rup.Checker.propagate_loop.body,ite_eq_right no,bind_ok]

theorem negate_none (s : rup.Checker) (row : Slice I32) (empty : row.val = []) :
    rup.Checker.implies_loop0_loop0 s.assigned s.trail row 0#usize true =
      ok (s.assigned,s.trail,true) := by
  have no : ¬ 0#usize < row.len := by change ¬ (0:Nat) < row.val.length; simp [empty]
  rw [rup.Checker.implies_loop0_loop0,loop.eq_1]
  simp only [rup.Checker.implies_loop0_loop0.body,ite_eq_right no,bind_ok]

theorem no_cleanup (s : rup.Checker) :
    rup.Checker.implies_loop0_loop1 s s.trail.len =
      ok (s.assigned,s.trail,s.binary,s.watched,s.clauses,s.closed,s.scratch) := by
  rw [rup.Checker.implies_loop0_loop1,loop.eq_1]
  simp only [rup.Checker.implies_loop0_loop1.body,ite_eq_right (lt_irrefl _),bind_ok]

theorem restore (s : rup.Checker) :
    Vec.resize core.clone.CloneU32 s.trail s.trail.len 0#u32 = ok s.trail := by
  obtain ⟨out,eq,resize⟩ := result_value
    (Vec.resize_spec core.clone.CloneU32 s.trail s.trail.len 0#u32 (by rfl))
  have same : out = s.trail := by
    apply Vec.ext
    rw [resize]
    change List.resize s.trail.val s.trail.val.length _ = _
    simp [List.resize]
  exact same ▸ eq

theorem empty_open (s : rup.Checker) (row : Slice I32) (empty : row.val = [])
    (alive : s.closed = false) (endQ : s.next = s.trail.len) :
    rup.Checker.implies s row = ok (false,s) := by
  have no : ¬ 0#usize < row.len := by change ¬ (0:Nat) < row.val.length; simp [empty]
  have body : rup.Checker.implies_loop0.body s row 0#usize = ok (done (false,s)) := by
    have openDb : ¬ s.closed = true := by simp [alive]
    have tested : rup.Checker.propagate
        {s with assigned := s.assigned, trail := s.trail} = ok (true,s) := drained s endQ
    simp only [rup.Checker.implies_loop0.body,ite_eq_right no,ite_eq_right openDb,
      negate_none s row empty,bind_ok]
    have clean := no_cleanup s
    have resized := restore s
    rw [← endQ] at clean resized
    simp [tested,bind_ok,clean,resized,← endQ]
  rw [rup.Checker.implies,rup.Checker.implies_loop0,loop.eq_1,body,bind_ok]

theorem empty_verdict (s : rup.Checker) (row : Slice I32) (empty : row.val = [])
    (endQ : s.next = s.trail.len) :
    rup.Checker.step s row = ok (s.closed,s) := by
  cases h : s.closed with
  | true => rw [closed_step s row h,empty,List.all_nil]
  | false => rw [rup.Checker.step,empty_open s row empty h endQ,bind_ok]; rfl

#print axioms rewind_steps
#print axioms reuse_steps
#print axioms prefixes_safe
#print axioms drained
#print axioms negate_none
#print axioms no_cleanup
#print axioms restore
#print axioms empty_open
#print axioms empty_verdict

end QueryChain
