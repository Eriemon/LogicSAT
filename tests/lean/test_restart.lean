import test_translation

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat


namespace Restart
open alloc.vec

theorem zero {T : Type} (inst : core.clone.Clone T) (v : Vec T) (x : T)
    (law : inst.clone x = ok x) :
    Vec.resize inst v 0#usize x = ok (Vec.new T) := by
  have spec := Vec.resize_spec inst v 0#usize x law
  cases e : (Vec.resize inst v 0#usize x).match with
  | ok z =>
    rw [Result.match.isOk.mp e,spec_ok] at spec
    rw [Result.match.isOk.mp e]
    congr 1
    apply Vec.ext
    simp [spec,Vec.new,List.resize]
  | div =>
    rw [Result.match.isDiv.mp e] at spec
    exact False.elim ((spec_div ..).mp spec)
  | vis e' k =>
    rw [Result.match.isVis.mp e] at spec
    exact False.elim ((spec_vis ..).mp spec)

theorem clear_rows (rows : sat.Rows U32) :
    sat.Rows.clear_rows core.marker.CopyU32 rows 0#u32 =
      sat.Rows.clear_rows core.marker.CopyU32 ⟨Vec.new _,Vec.new _⟩ 0#u32 := by
  simp only [sat.Rows.clear_rows,
    zero core.marker.CopyU32.cloneInst _ 0#u32 (by rfl),
    zero core.clone.CloneUsize _ 0#usize (by rfl)]

theorem clear_buckets {T : Type} (inst : core.marker.Copy T) (v : sat.WatchLists T)
    (n : Usize) (x : T) (law : inst.cloneInst.clone x = ok x) :
    sat.WatchLists.clear_buckets inst v n x =
      sat.WatchLists.clear_buckets inst ⟨Vec.new _,Vec.new _⟩ n x := by
  simp only [sat.WatchLists.clear_buckets, sat.Span.Insts.CoreDefaultDefault.default,
    bind_ok, zero sat.Span.Insts.CoreCloneClone _ _ (by rfl),
    zero inst.cloneInst _ x law]

-- The entire computation on the replacement formula is independent
-- of every field of the old checker, including a prior conflict.
theorem forget (a b : rup.Checker) (n : Usize) (rows : Slice (Vec I32)) :
    rup.Checker.restart a n rows = rup.Checker.restart b n rows := by
  simp only [rup.Checker.restart,
    zero core.clone.CloneBool _ false (by rfl),
    zero core.clone.CloneU32 _ 0#u32 (by rfl),
    clear_rows,
    clear_buckets core.marker.CopyU32 _ _ 0#u32 (by rfl),
    clear_buckets rup.Watch.Insts.CoreMarkerCopy _ _ _ (by rfl)]

def clean (n : Nat) (s : rup.Checker) :=
  s.assigned.val = List.replicate n false ∧ s.next = 0#usize ∧ s.closed = false ∧
  s.trail.val = [] ∧ s.scratch.val = [] ∧ s.clauses.offsets.val = [0#usize] ∧
  s.clauses.data.val = [] ∧ s.binary.data.val = [] ∧ s.watched.data.val = [] ∧
  s.binary.spans.val = List.replicate n (⟨0#usize,0#u32,0#u32⟩ : sat.Span) ∧
  s.watched.spans.val = s.binary.spans.val

theorem no_rows (s : rup.Checker) (rows : Slice (Vec I32)) (nil : rows.val = []) :
    rup.Checker.restart_loop s rows 0#usize ⦃ t => t = s ⦄ := by
  unfold rup.Checker.restart_loop
  apply loop.spec_decr_nat (fun _ => 0) (fun p => p = (s,0#usize))
  · rintro _ rfl
    have stop : ¬0#usize < rows.len := by
      change ¬ (0 : Nat) < rows.val.length
      simp [nil]
    simp only [rup.Checker.restart_loop.body,ite_eq_right stop]
    exact (spec_ok ..).mpr rfl
  · rfl

theorem buckets {T : Type} (inst : core.marker.Copy T) (w : sat.WatchLists T)
    (n : Usize) (x : T) (law : inst.cloneInst.clone x = ok x) :
    sat.WatchLists.clear_buckets inst w n x ⦃ out =>
      out.data.val = [] ∧ out.spans.val = List.replicate n.val ⟨0#usize,0#u32,0#u32⟩ ⦄ := by
  let blank : sat.Span := ⟨0#usize,0#u32,0#u32⟩
  simp only [sat.WatchLists.clear_buckets,sat.Span.Insts.CoreDefaultDefault.default,
    zero sat.Span.Insts.CoreCloneClone _ _ (by rfl),zero inst.cloneInst _ x law,bind_ok]
  apply spec_bind (Vec.resize_spec sat.Span.Insts.CoreCloneClone (Vec.new _) n blank (by rfl))
  intro slots hs
  apply (spec_ok ..).mpr
  change (Vec.new T).val = [] ∧ slots.val = List.replicate n.val blank
  rw [hs]
  simp [List.resize,Vec.new]

theorem empty_restart (s : rup.Checker) (n : Usize) (rows : Slice (Vec I32))
    (fit : 2*n.val+2 ≤ Usize.max) (nil : rows.val = []) :
    rup.Checker.restart s n rows ⦃ clean (2*n.val+2) ⦄ := by
  unfold rup.Checker.restart
  apply spec_bind (UScalar.mul_spec (x := 2#usize) (y := n) (by scalar_tac))
  intro twice two
  apply spec_bind (UScalar.add_spec (x := twice) (y := 2#usize) (by scalar_tac))
  intro size eq
  have len : size.val = 2*n.val+2 := by scalar_tac
  simp only [zero core.clone.CloneBool _ false (by rfl),zero core.clone.CloneU32 _ _ (by rfl),
    sat.Rows.clear_rows,
    zero core.clone.CloneUsize _ _ (by rfl),bind_ok,Std.bind_assoc]
  apply spec_bind (Vec.resize_spec core.clone.CloneBool (Vec.new _) size false (by rfl))
  intro values hv
  apply spec_bind (Vec.push_spec (Vec.new Usize) 0#usize (by simp [Vec.new]; scalar_tac))
  intro offsets ho
  apply spec_bind (buckets core.marker.CopyU32 s.binary size 0#u32 (by rfl))
  intro binary hb
  apply spec_bind (buckets rup.Watch.Insts.CoreMarkerCopy s.watched size ⟨0#u32,0#u32⟩ (by rfl))
  intro watched hw
  apply spec_mono (no_rows _ rows nil)
  intro t ht
  subst t
  simp [clean,hv,ho,Vec.new,List.resize,hb.1,hb.2,hw.1,hw.2,len]

def resetKey (bits : List Bool) (k : U32) := bits.set (index k).val false

-- Match every write to the actual temporary suffix. Relocation can
-- change the watch arena during propagation; cleanup must preserve it.
theorem cleanup (s : rup.Checker) (mark : Usize)
    (fit : mark.val ≤ s.trail.val.length)
    (valid : ∀ i, mark.val ≤ i → i < s.trail.val.length →
      (index s.trail.val[i]!).val < s.assigned.val.length) :
    rup.Checker.implies_loop0_loop1 s mark ⦃ out =>
      out.1.val = (s.trail.val.drop mark.val).foldl resetKey s.assigned.val ∧
      out.2 = (s.trail,s.binary,s.watched,s.clauses,s.closed,s.scratch) ⦄ := by
  let result := (s.trail.val.drop mark.val).foldl resetKey s.assigned.val
  let inv : rup.Checker × Usize → Prop := fun (t,i) =>
    ∃ v : Vec Bool, t = {s with assigned := v} ∧ v.val.length = s.assigned.val.length ∧
      mark.val ≤ i.val ∧ i.val ≤ s.trail.val.length ∧
      (s.trail.val.drop i.val).foldl resetKey v.val = result
  unfold rup.Checker.implies_loop0_loop1
  apply loop.spec_decr_nat (fun p => s.trail.val.length-p.2.val) inv
  · rintro ⟨t,i⟩ ⟨v,rfl,len,lo,hi,eq⟩
    simp only [rup.Checker.implies_loop0_loop1.body,Vec.index_slice_index,
      Vec.index_mut_slice_index,lift,bind_ok]
    split
    next work =>
      have inside : i.val < s.trail.val.length := work
      apply spec_bind (Vec.index_usize_spec s.trail i inside)
      intro key read
      have bound := valid i.val lo inside
      rw [getElem!_pos s.trail.val _ inside,← read,← len] at bound
      apply spec_bind (Vec.index_mut_usize_spec v (index key) bound)
      rintro ⟨_,put⟩ h
      simp only [uncurry'_pair] at h
      apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro j step
      have inc : j.val = i.val+1 := by simpa using step
      apply (spec_ok ..).mpr
      refine ⟨⟨put false,rfl,?_,by omega,by omega,?_⟩,?_⟩
      · simp [h.2,len]
      · rw [List.drop_eq_getElem_cons inside,← read,List.foldl_cons] at eq
        rw [inc,h.2,Vec.set_val_eq]
        exact eq
      · exact show s.trail.val.length - j.val < s.trail.val.length - i.val by omega
    next stop =>
      have endAt : i.val = s.trail.val.length := by scalar_tac
      rw [endAt,List.drop_length,List.foldl_nil] at eq
      exact (spec_ok ..).mpr ⟨eq,rfl⟩
  · exact ⟨s.assigned,rfl,rfl,le_rfl,fit,rfl⟩

def queries (s : rup.Checker) : List (Slice I32) → Result (List Bool × rup.Checker)
  | [] => ok ([],s)
  | r :: rs => do
    let (answer,t) ← rup.Checker.step s r
    let (answers,u) ← queries t rs
    ok (answer :: answers,u)

theorem session_independent (a b : rup.Checker) (n : Usize) (rows : Slice (Vec I32))
    (rs : List (Slice I32)) :
    (do let current ← rup.Checker.restart a n rows; queries current rs) =
    (do let current ← rup.Checker.restart b n rows; queries current rs) := by
  rw [forget a b]
  rfl

#print axioms zero
#print axioms clear_rows
#print axioms clear_buckets
#print axioms forget
#print axioms no_rows
#print axioms buckets
#print axioms empty_restart
#print axioms cleanup
#print axioms session_independent

end Restart
