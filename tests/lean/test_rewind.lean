import test_rollback
import test_retention

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Rewind
open CDCLSource SearchChain Propagation Translation Reachable Chain Analysis Incremental Rollback Retention alloc.vec

theorem rewind_exact {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (base db : DB) (tr : List Entry) (v : Entries)
    (h : Stable s base db tr v) (target : Usize) (le : target ≤ s.depth) :
    sat.Search.rewind ops s target ⦃ t =>
      ∃ w, Stable t base db (shortened target.val tr) w ∧
        t.consumed.val = t.log.val.length ∧ t.depth = target ⦄ := by
  unfold sat.Search.rewind
  apply spec_bind (exposes _ _ (rollback_ready ops s h.2.1 target))
  rintro ⟨n,t⟩ ⟨⟨shape,eq⟩,call⟩
  have after := rollback_stable ops s base db tr v h target le
  rw [call,spec_ok] at after
  obtain ⟨w,live,consumed⟩ := after
  dsimp only at shape eq
  have small : n.val ≤ t.log.val.length := by
    have bound := undo_le s.level.val s.log.val target s.values.val s.log.val.length
    rw [← eq] at bound
    rw [shape]
    exact bound
  apply spec_bind (Vec.resize_spec core.clone.CloneUsize t.log n 0#usize (by rfl))
  intro log hv
  have matchesClip : log = clip t.log n.val := by
    apply Vec.ext
    rw [hv,clip_val]
    simp [List.resize,Nat.sub_eq_zero_of_le small]
  rw [matchesClip]
  apply (spec_ok ..).mpr
  exact ⟨w,live,consumed,show t.depth = target by rw [shape]⟩

theorem live_level {A : Type} (s : sat.Search A)
    {base db : DB} {tr : List Entry} {v : Entries} (h : Stable s base db tr v)
    (l : I32) (nz : l ≠ 0#i32) (valid : (variableOf l).val < v.size)
    (holds : s.values.val[(variableOf l).val]! = l) :
    s.level.val[(variableOf l).val]!.val ≤ s.depth.val := by
  have inside : (variableOf l).val < s.values.val.length := by rw [h.2.1.2.1]; exact valid
  have actual : s.values.val[(variableOf l).val]? = some l := by
    rw [getElem?_pos s.values.val _ inside,← getElem!_pos s.values.val _ inside,holds]
  have live := (h.2.1.2.2.2.2 _ _ actual).2 nz
  obtain ⟨y,mem,idx⟩ := List.mem_map.mp live
  obtain ⟨rank,found⟩ := List.getElem?_of_mem mem
  have fits := (List.getElem?_eq_some_iff.mp found).choose
  have len := h.1.2.1.1
  have hr : rank < tr.reverse.length := by omega
  obtain ⟨x,word,d,c,read,_,level,_,_,_,eq⟩ :=
    h.1.2.1.2 rank _ (getElem?_pos tr.reverse rank hr)
  have same := Option.some.inj (found.symm.trans read)
  have pos : x.val = (variableOf l).val := same ▸ idx
  have top := (shortened_exact h.1.2.2 0).2 tr.reverse[rank]
    (List.mem_reverse.mp (List.getElem_mem _))
  obtain ⟨validSlot,lookup⟩ := List.getElem?_eq_some_iff.mp level
  rw [eq] at top
  rw [← pos,getElem!_pos s.level.val x.val validSlot,lookup,h.2.2]
  exact top

def reuse {A : Type} (ops : sat.Activity A) (s : sat.Search A) (units : Slice I32) :=
  do
    let k ← sat.retained_level units s.values.slice s.level.slice s.cause.slice
    let t ← if s.depth > k then sat.Search.rewind ops s k else ok s
    ok (k,t)

theorem reuse_exact {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (base db : DB) (tr : List Entry) (v : Entries)
    (h : Stable s base db tr v) (units : Slice I32)
    (valid : ∀ l ∈ units.val, l ≠ 0#i32 ∧ (variableOf l).val < v.size) :
    reuse ops s units ⦃ out =>
      let k := out.1
      let t := out.2
      t.depth = k ∧
      covers 0#usize k (units.val.map (request s.values.slice s.level.slice s.cause.slice)) ∧
      (∃ w, Stable t base db (shortened k.val tr) w) ∧
      (s.depth > k → t.consumed.val = t.log.val.length) ⦄ := by
  have ranges : within units s.values.slice s.level.slice s.cause.slice := by
    intro l hl
    have ok := (valid l hl).2
    obtain ⟨_,vsize,csize,lsize,_⟩ := h.2.1
    exact ⟨show (variableOf l).val < s.values.val.length by omega,
      show (variableOf l).val < s.level.val.length by omega,
      show (variableOf l).val < s.cause.val.length by omega⟩
  unfold reuse
  apply spec_bind (retained_exact _ _ _ _ ranges)
  intro k result
  have le : k ≤ s.depth := by
    by_cases positive : 0 < k.val
    · obtain ⟨a,mem,lvl,equal,_⟩ := result.2.2.2 k.val positive le_rfl
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
      have bound := live_level s h l (valid l hl).1 (valid l hl).2 equal
      change s.level.val[(variableOf l).val]!.val = k.val at lvl
      rw [lvl] at bound
      exact bound
    · exact show k.val ≤ s.depth.val by omega
  split
  next drop =>
    apply spec_bind (rewind_exact ops s base db tr v h k le)
    rintro t ⟨w,stable,consumed,depth⟩
    exact (spec_ok ..).mpr ⟨depth,result.2,⟨w,stable⟩,fun _ => consumed⟩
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
    refine ⟨eq,result.2,⟨v,?_⟩,fun drop => (no drop).elim⟩
    simpa only [short] using h

#print axioms rewind_exact
#print axioms live_level
#print axioms reuse_exact

end Rewind
