import test_analysis

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Retention
open CDCLSource SearchChain Propagation Translation Reachable Chain Analysis alloc.vec

def request (values : Slice I32) (levels : Slice Usize)
    (causes : Slice (Option Usize)) (l : I32) : Request :=
  let x := (index (magnitude l)).val
  ⟨l,values.val[x]!,levels.val[x]!,causes.val[x]!.isSome⟩

def within (units values : Slice I32) (levels : Slice Usize) (causes : Slice (Option Usize)) :=
  ∀ l ∈ units.val, let x := (index (magnitude l)).val
    x < values.val.length ∧ x < levels.val.length ∧ x < causes.val.length

-- The expected result is fixed at the start. A failed comparison
-- must return immediately, even if later assumptions match.
theorem retained_exact (units values : Slice I32) (levels : Slice Usize)
    (causes : Slice (Option Usize)) (safe : within units values levels causes) :
    sat.retained_level units values levels causes ⦃ final =>
      CDCLSource.scan 0#usize (units.val.map (request values levels causes)) = ok final ∧
      covers 0#usize final (units.val.map (request values levels causes)) ⦄ := by
  let f := request values levels causes
  have total := scan_covers 0#usize (units.val.map f)
  let inv := fun state : Usize × Usize =>
    state.2.val ≤ units.val.length ∧
    CDCLSource.scan state.1 ((units.val.drop state.2.val).map f) = CDCLSource.scan 0#usize (units.val.map f)
  have conclude (j : Usize) (eq : CDCLSource.scan 0#usize (units.val.map f) = ok j) :
      covers 0#usize j (units.val.map f) := by
    rw [eq,spec_ok] at total
    exact total
  unfold sat.retained_level sat.retained_level_loop
  apply loop.spec_decr_nat (fun p => units.val.length - p.2.val) inv
  · rintro ⟨k,i⟩ ⟨bound,previous⟩
    change i.val ≤ units.val.length at bound
    change CDCLSource.scan k ((units.val.drop i.val).map f) = _ at previous
    simp only [sat.retained_level_loop.body]
    split
    next inside =>
      have fit : i.val < units.val.length := inside
      apply spec_bind (Slice.index_usize_spec units i fit)
      intro l read
      have mem : l ∈ units.val := read ▸ List.getElem_mem _
      obtain ⟨valueOK,levelOK,causeOK⟩ := safe l mem
      simp only [unsigned_abs_correct,bind_ok,lift]
      let x := index (magnitude l)
      apply spec_bind (Slice.index_usize_spec values x valueOK)
      intro v hv
      apply spec_bind (Slice.index_usize_spec levels x levelOK)
      intro d hd
      apply spec_bind (Slice.index_usize_spec causes x causeOK)
      intro c hc
      have req : f l = ⟨l,v,d,c.isSome⟩ := by
        unfold f request
        simp only [getElem!_pos values.val (index (magnitude l)).val valueOK,getElem!_pos levels.val (index (magnitude l)).val levelOK,
          getElem!_pos causes.val (index (magnitude l)).val causeOK,hv,hd,hc,x]
      rw [List.drop_eq_getElem_cons fit,← read,List.map_cons,req,CDCLSource.scan] at previous
      have isSome : core.option.Option.is_some c = c.isSome := by cases c <;> rfl
      rw [isSome]
      apply spec_bind (exposes _ _ (keep_exact k l v d c.isSome))
      intro next pr
      simp only [pr.2,bind_ok] at previous
      cases next with
      | none =>
        apply (spec_ok ..).mpr
        exact ⟨previous.symm,conclude _ previous.symm⟩
      | some j =>
        apply spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro n hn
        have inc : n.val = i.val+1 := by simpa using hn
        apply (spec_ok ..).mpr
        exact ⟨⟨by change n.val ≤ units.val.length; omega,by simpa [inc] using previous⟩,
          by change units.val.length-n.val < units.val.length-i.val; omega⟩
    next stop =>
      have last : i.val = units.val.length := by scalar_tac
      rw [last,List.drop_length,List.map_nil,CDCLSource.scan] at previous
      exact (spec_ok ..).mpr ⟨previous.symm,conclude _ previous.symm⟩
  · simp [inv]

-- Binary validation consumes the old bucket in order, including
-- assignments made earlier in the same bucket. A conflict ends the scan.
inductive Checked (w : sat.WatchLists U32) (lo : Nat)
    (initial : Vec Bool) (start : Vec U32) : Nat → Vec Bool → Vec U32 → Prop where
  | beginScan : Checked w lo initial start lo initial start
  | extend {j v t a u l}
      (prior : Checked w lo initial start j v t)
      (read : w.data.val[j]? = some l)
      (pos : (index l).val < v.slice.length)
      (neg : (opposite l).val < v.slice.length)
      (step : ForceCheck.outcome v.slice t l pos neg (true,a,u)) :
      Checked w lo initial start (j+1) ⟨a⟩ u

def stopping (w : sat.WatchLists U32) (lo hi : Nat) (initial : Vec Bool) (start : Vec U32)
    (result : Bool × Vec Bool × Vec U32 × sat.WatchLists U32) :=
  result.2.2.2 = w ∧
  if result.1 then Checked w lo initial start hi result.2.1 result.2.2.1
  else ∃ j l, j < hi ∧ Checked w lo initial start j result.2.1 result.2.2.1 ∧
    w.data.val[j]? = some l ∧ result.2.1.val[(opposite l).val]? = some true

theorem rup_binary (w : sat.WatchLists U32) (initial : Vec Bool) (start : Vec U32)
    (range : Interval)
    (ordered : range.start.val ≤ range.end.val)
    (bounded : range.end.val ≤ w.data.val.length)
    (room : start.val.length + (range.end.val-range.start.val) ≤ Usize.max)
    (valid : ∀ j, range.start.val ≤ j → j < range.end.val →
      let l := w.data.val[j]!
      (index l).val < initial.val.length ∧ (opposite l).val < initial.val.length) :
    rup.Checker.propagate_binary_loop initial start w range ⦃
      stopping w range.start.val range.end.val initial start ⦄ := by
  let inv : Vec Bool × Vec U32 × Interval → Prop := fun (v,t,r) =>
    range.start.val ≤ r.start.val ∧ r.start.val ≤ range.end.val ∧ r.end = range.end ∧
    v.val.length = initial.val.length ∧
    t.val.length + (range.end.val-r.start.val) ≤ Usize.max ∧
    Checked w range.start.val initial start r.start.val v t
  unfold rup.Checker.propagate_binary_loop
  apply loop.spec_decr_nat (fun p => range.end.val - p.2.2.start.val) inv
  · rintro ⟨v,t,r⟩ ⟨lo,hi,last,len,space,prior⟩
    simp only [rup.Checker.propagate_binary_loop.body, Vec.index_slice_index,
      lift,Vec.deref_mut,bind_ok,last]
    split
    next inside =>
      have work : r.start.val < range.end.val := inside
      have slot : r.start.val < w.data.val.length := by omega
      apply spec_bind (Vec.index_usize_spec w.data r.start slot)
      intro l read
      have pos := valid _ lo work
      simp only [getElem!_pos w.data.val r.start.val slot,← read,← len] at pos
      have hv : w.data.val[r.start.val]? = some l := by rw [getElem?_pos w.data.val r.start.val slot,read]
      apply spec_bind (force_correct v.slice t l pos.1 pos.2 (by omega))
      rintro ⟨b,a,u⟩ step
      cases b
      · apply (spec_ok ..).mpr
        unfold outcome at step
        split at step
        next conflict =>
          obtain ⟨rfl,rfl⟩ : a = v.slice ∧ u = t := by simpa using step
          refine ⟨rfl,r.start.val,l,work,prior,hv,?_⟩
          change v.val[(opposite l).val]? = some true
          rw [getElem?_pos v.val _ pos.2]
          exact congrArg some conflict
        next =>
          split at step <;> simp at step
      · have sizes : a.val.length = v.val.length ∧ u.val.length ≤ t.val.length+1 := by
          unfold outcome at step
          split at step
          · simp at step
          · split at step
            · obtain ⟨rfl,rfl⟩ : a = v.slice ∧ u = t := by simpa using step
              exact ⟨rfl,by omega⟩
            · obtain ⟨_,ha,hu⟩ := step
              change a = _ at ha
              change u.val = _ at hu
              rw [ha,hu,Slice.set_val_eq,List.length_set,List.length_append]
              exact ⟨rfl,le_rfl⟩
        apply spec_bind (UScalar.add_spec (x := r.start) (y := 1#usize) (by scalar_tac))
        intro k hk
        have inc : k.val = r.start.val+1 := by simpa using hk
        apply (spec_ok ..).mpr
        refine ⟨⟨?_,?_,rfl,sizes.1.trans len,?_,?_⟩,?_⟩
        · exact show range.start.val ≤ k.val by omega
        · exact show k.val ≤ range.end.val by omega
        · exact show u.val.length + (range.end.val-k.val) ≤ Usize.max by omega
        · simp only [inc]
          exact .extend prior hv pos.1 pos.2 step
        · exact show range.end.val-k.val < range.end.val-r.start.val by omega
    next no =>
      have eq : r.start.val = range.end.val := by scalar_tac
      rw [eq] at prior
      exact (spec_ok ..).mpr ⟨rfl,prior⟩
  · exact ⟨le_rfl,ordered,rfl,rfl,room,.beginScan⟩

#print axioms retained_exact
#print axioms rup_binary


end Retention
