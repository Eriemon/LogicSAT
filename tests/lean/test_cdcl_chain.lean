import test_propagation

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Chain
open SearchChain Translation Propagation alloc.vec

def Trail {A : Type} (s : sat.Search A) : Prop :=
  s.consumed.val ≤ s.log.val.length ∧ s.log.val.Nodup ∧
  ∀ x ∈ s.log.val, ∃ l : I32, s.values.val[x.val]? = some l ∧ l ≠ 0#i32

def Grows {A : Type} (s t : sat.Search A) : Prop :=
  s.log.val <+: t.log.val ∧ s.values.val.length = t.values.val.length ∧
  ∀ x ∈ s.log.val, t.values.val[x.val]? = s.values.val[x.val]?

theorem grows_refl {A : Type} (s : sat.Search A) : Grows s s :=
  ⟨List.prefix_refl _,rfl,by intros; rfl⟩

theorem grows_trans {A : Type} {s t u : sat.Search A}
    (a : Grows s t) (b : Grows t u) : Grows s u := by
  refine ⟨a.1.trans b.1, a.2.1.trans b.2.1, ?_⟩
  intro x hx
  exact (b.2.2 x (a.1.subset hx)).trans (a.2.2 x hx)

theorem trail_bound {A : Type} (s : sat.Search A) (h : Trail s) :
    s.log.val.length ≤ s.values.val.length := by
  have nd : (s.log.val.map UScalar.val).Nodup :=
    h.2.1.map (fun _ _ eq => UScalar.eq_of_val_eq eq)
  have sub : s.log.val.map UScalar.val ⊆ List.range s.values.val.length := by
    intro x mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    obtain ⟨l,read,_⟩ := h.2.2 k hk
    apply List.mem_range.mpr
    exact (List.getElem?_eq_some_iff.mp read).choose
  simpa using nd.length_le_of_subset sub

theorem extend_trail {A : Type} (s t : sat.Search A) (h : Trail s) (x : Usize) (l : I32)
    (nz : l ≠ 0#i32) (free : s.values.val[x.val]? = some 0#i32)
    (log : t.log.val = s.log.val ++ [x]) (vs : t.values.val = s.values.val.set x.val l)
    (same : t.consumed = s.consumed) : Trail t ∧ Grows s t := by
  have fresh : x ∉ s.log.val := by
    intro inLog
    obtain ⟨old,eq,ne⟩ := h.2.2 x inLog
    exact ne (Option.some.inj (eq.symm.trans free))
  have preserve (y : Usize) (hy : y ∈ s.log.val) :
      t.values.val[y.val]? = s.values.val[y.val]? := by
    rw [vs,List.getElem?_set_ne]
    exact fun eq => fresh (UScalar.eq_of_val_eq eq ▸ hy)
  refine ⟨⟨?_,?_,?_⟩, ?_, ?_,preserve⟩
  · rw [log,same,List.length_append]
    exact Nat.le_trans h.1 (Nat.le_add_right ..)
  · rw [log,List.nodup_append_comm,List.singleton_append,List.nodup_cons]
    exact ⟨fresh,h.2.1⟩
  · intro y hy
    rw [log,List.mem_append,List.mem_singleton] at hy
    rcases hy with old|rfl
    · rw [preserve _ old]
      exact h.2.2 _ old
    · have valid := (List.getElem?_eq_some_iff.mp free).choose
      exact ⟨l, by simp [vs,valid],nz⟩
  · rw [log]
    exact List.prefix_append ..
  · simp [vs]

def Advances {A : Type} (s t : sat.Search A) :=
  Trail t ∧ Grows s t ∧ t.consumed = s.consumed

theorem visited_valid {A : Type} {s t : sat.Search A} {lo hi : Nat}
    (start : Trail s) (run : Visited s lo hi t)
    (legal : ∀ i, lo ≤ i → i < hi → ∀ w : sat.Watch, s.binary.data.val[i]? = some w →
       w.other ≠ 0#i32) :
    lo ≤ hi ∧ Advances s t := by
  induction run with
  | initial => exact ⟨Nat.le_refl _,start,grows_refl _,rfl⟩
  | @held i u w _ _ _ _ ih =>
    obtain ⟨le,h⟩ := ih (fun j low lt => legal j low (by omega))
    exact ⟨by omega,h⟩
  | @forced i u w _ slot free trail eq ih =>
    obtain ⟨le,inv,gs,cons⟩ := ih (fun j low lt => legal j low (by omega))
    have nz := legal i le (Nat.lt_succ_self _) w slot
    let t := { u with values := u.values.set (addr w) w.other
                     , level := u.level.set (addr w) u.depth
                     , cause := u.cause.set (addr w) (some (index w.id))
                     , log := trail }
    have delta := extend_trail u t inv (addr w) w.other nz free eq (Vec.set_val_eq ..) rfl
    exact ⟨by omega,delta.1,grows_trans gs delta.2,cons⟩

theorem complete_valid {A : Type} {s t : sat.Search A} {lo hi : Nat} {o : Option Usize}
    (start : Trail s) (run : Complete s lo hi (o,t))
    (legal : ∀ i, lo ≤ i → i < hi → ∀ w : sat.Watch, s.binary.data.val[i]? = some w →
       w.other ≠ 0#i32) :
    Advances s t := by
  cases o with
  | none => exact (visited_valid start run legal).2
  | some id =>
    obtain ⟨i,lt,vis,_⟩ := run
    exact (visited_valid start vis (fun j low h => legal j low (by omega))).2

abbrev Interval := core.ops.range.Range Usize

def RowSafe {A : Type} (s : sat.Search A) (id : Usize) (lit : I32) :=
  ∃ lo hi : Usize,
    s.db.offsets.val[id.val]? = some lo ∧ s.db.offsets.val[id.val+1]? = some hi ∧
    lo.val + 2 ≤ hi.val ∧ hi.val ≤ s.db.data.val.length ∧
    ∀ row : Slice I32, row.val = s.db.data.val.slice lo.val hi.val →
    ∀ f : I32, f.val = -lit.val →
      (row.val[0]! = f ∨ row.val[1]! = f) ∧
      (∀ l ∈ row.val, ValidLiteral s.values.slice l) ∧
      s.values.val[(variableOf f).val]!.val = -f.val

abbrev fetch := @sat.Rows.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut I32

theorem row_fetch {A : Type} (s : sat.Search A) (id : Usize) (lit : I32)
    (ready : RowSafe s id lit) :
    fetch s.db id ⦃ p => 2 ≤ p.1.val.length ∧
      ∀ f : I32, f.val = -lit.val →
       (p.1.val[0]! = f ∨ p.1.val[1]! = f) ∧
       (∀ l ∈ p.1.val, ValidLiteral s.values.slice l) ∧
       s.values.val[(variableOf f).val]!.val = -f.val ⦄ := by
  obtain ⟨lo,hi,low,high,le,fit,good⟩ := ready
  obtain ⟨l,hl⟩ := List.getElem?_eq_some_iff.mp low
  obtain ⟨h,hh⟩ := List.getElem?_eq_some_iff.mp high
  simp only [fetch, sat.Rows.Insts.CoreOpsIndexIndexMutUsizeSlice.index_mut,Vec.index_slice_index]
  apply spec_bind (Vec.index_usize_spec _ _ l)
  intro a ha
  rw [hl] at ha
  subst a
  apply spec_bind (UScalar.add_spec (x := id) (y := 1#usize) (by scalar_tac))
  intro j hj
  have step : j.val = id.val + 1 := by simpa using hj
  apply spec_bind (Vec.index_usize_spec s.db.offsets j (by scalar_tac))
  intro b hb
  have eq : b = hi := by rw [hb]; simpa only [step] using hh
  clear hb
  subst b
  apply spec_bind (Vec.index_mut_Range_spec s.db.data ⟨lo,hi⟩ (show lo ≤ hi by scalar_tac) fit)
  rintro ⟨row,put⟩ hr
  simp only [uncurry'_pair] at hr
  apply (spec_ok ..).mpr
  refine ⟨?_,good row hr.1⟩
  change 2 ≤ row.length
  have len : row.length = hi.val - lo.val := hr.2.1
  omega

-- Physical assumptions refer to the current heap, including the tail
-- moved into the current position on the preceding iteration.
def Room {A : Type} (s : sat.Search A) (event : Usize) (a : Interval) :=
  ∃ src : sat.Span, ∃ h : event.val < s.watches.spans.val.length,
    s.watches.spans.val[event.val] = src ∧ src.start.val ≤ a.start.val ∧
    a.end.val = src.start.val + src.len.val ∧ a.end.val ≤ s.watches.data.val.length

def SlotSafe {A : Type} (s : sat.Search A) (event : Usize) (lit : I32) (a : Interval) :=
  Room s event a ∧ lit.val ≠ IScalar.min .I32 ∧
  ∃ w : sat.Watch, s.watches.data.val[a.start.val]? = some w ∧
    (addr w).val < s.values.val.length ∧
    (s.values.val[(addr w).val]! ≠ w.other →
      RowSafe s (index w.id) lit ∧ s.values.val.length ≤ s.cause.val.length ∧
      s.values.val.length ≤ s.level.val.length ∧ s.log.val.length < Usize.max ∧
      ∀ n d : I32, ValidLiteral s.values.slice n → s.values.val[(variableOf n).val]!.val ≠ -n.val →
        d.val = -n.val → (magnitude d).val < 2147483648 ∧
        ∀ dst : Usize, dst.val = WatchBucket.address d → event ≠ dst ∧
          ∃ target : sat.Span, ∃ inside : dst.val < s.watches.spans.val.length,
            s.watches.spans.val[dst.val] = target ∧ CanPush target s.watches.data.val.length)

theorem exposes {α : Type} (m : Result α) (p : α → Prop) (h : m ⦃ p ⦄) :
    m ⦃ x => p x ∧ m = ok x ⦄ := by
  cases eq : m.match with
  | ok x =>
    rw [Result.match.isOk.mp eq] at h ⊢
    exact (spec_ok ..).mpr ⟨(spec_ok ..).mp h,rfl⟩
  | div =>
    rw [Result.match.isDiv.mp eq] at h
    exact False.elim ((spec_div ..).mp h)
  | vis e k =>
    rw [Result.match.isVis.mp eq] at h
    exact False.elim ((spec_vis ..).mp h)

abbrev Window (A : Type) := sat.Search A × Interval

def WindowStep {A : Type} (s : sat.Search A) (a : Interval) :
    ControlFlow (Window A) (Option Usize × sat.Search A) → Prop
  | .done (o,t) => Advances s t ∧ (o = none → a.start.val ≥ a.end.val)
  | .cont (t,b) => Advances s t ∧ b.end.val - b.start.val < a.end.val - a.start.val

theorem step_prev {A : Type} (s : sat.Search A) (h : Trail s)
    (db : sat.Rows I32) (wl : sat.WatchLists sat.Watch) :
    Advances s {s with db := db, watches := wl} :=
  ⟨h,grows_refl _,rfl⟩

theorem long_step {A : Type} (ops : sat.Activity A)
    (s : sat.Search A) (event : Usize) (lit : I32) (a : Interval)
    (h : Trail s) (safe : a.start.val < a.end.val → SlotSafe s event lit a) :
    sat.Search.propagate_watches_loop.body ops event lit s a ⦃ WindowStep s a ⦄ := by
  simp only [sat.Search.propagate_watches_loop.body, Vec.index_slice_index,
    Vec.index_mut_slice_index, lift, bind_ok]
  split
  next hit =>
    have lt : a.start.val < a.end.val := hit
    obtain ⟨room,sign,w,slot,addrOK,check⟩ := safe lt
    obtain ⟨ix,read⟩ := List.getElem?_eq_some_iff.mp slot
    apply spec_bind (Vec.index_usize_spec s.watches.data a.start ix)
    intro item eq
    rw [read] at eq
    subst item
    simp only [unsigned_abs_correct,bind_ok]
    apply spec_bind (Vec.index_usize_spec s.values _ addrOK)
    intro block hb
    split
    next openSlot =>
      have ne : s.values.val[(addr w).val]! ≠ w.other := by
        rw [getElem!_pos s.values.val _ addrOK,← hb]
        exact bne_iff_ne.mp openSlot
      obtain ⟨db,reasonOK,levelOK,logSpace,destination⟩ := check ne
      apply spec_bind (row_fetch s _ _ db)
      rintro ⟨row,put⟩ reflRow
      apply spec_bind (IScalar.neg_step lit sign)
      intro f hf
      obtain ⟨watched,valid,trigger⟩ := reflRow.2 f hf
      rw [show s.values.deref = s.values.slice by apply Slice.ext; simp [Vec.deref]; rfl]
      apply spec_bind (spec_and (inspect_exact row s.values.slice f reflRow.1 watched valid)
        (move_not_trigger row s.values.slice f reflRow.1 watched valid trigger))
      rintro ⟨⟨keep,action⟩,result⟩ inspect
      apply spec_bind (Vec.index_mut_usize_spec s.watches.data a.start ix)
      rintro ⟨before,store⟩ slotUpdate
      simp only [uncurry'_pair,read] at slotUpdate
      obtain ⟨he,hs⟩ := slotUpdate
      subst before store
      obtain ⟨⟨perm,r,hr,eq,kind⟩,moved⟩ := inspect
      change keep = r.val[0]! at eq
      change Outcome r s.values.slice action result at kind
      let changed := { s.watches with data := s.watches.data.set a.start { w with other := keep } }
      let t := {s with watches := changed, db := put result}
      cases action with
      | Satisfied =>
        apply spec_bind (UScalar.add_spec (x := a.start) (y := 1#usize) (by scalar_tac))
        intro j hj
        apply (spec_ok ..).mpr
        refine ⟨step_prev s h _ _,show a.end.val - j.val < a.end.val - a.start.val by scalar_tac⟩
      | Conflict =>
        apply (spec_ok ..).mpr
        exact ⟨step_prev s h _ _,by simp⟩
      | Unit =>
        have size := hr.1.length_eq
        have low := reflRow.1
        change 2 ≤ row.val.length at low
        have hitKeep : keep ∈ row.val := by
          rw [eq,getElem!_pos r.val 0 (by omega)]
          exact hr.1.mem_iff.mp (List.getElem_mem _)
        have ok := valid keep hitKeep
        have bound : (variableOf keep).val < s.values.val.length := ok.1
        have unused : s.values.val[(variableOf keep).val] = 0#i32 := by
          have zero : s.values.val[(variableOf r.val[0]!).val]! = 0#i32 := kind.1
          rw [← eq,getElem!_pos s.values.val _ bound] at zero
          exact zero
        apply spec_bind (record_exact ops t keep (some (index w.id)) bound unused
          (Nat.lt_of_lt_of_le bound reasonOK) (Nat.lt_of_lt_of_le bound levelOK) logSpace)
        intro u post
        obtain ⟨trail,added,post⟩ := post
        apply spec_bind (UScalar.add_spec (x := a.start) (y := 1#usize) (by scalar_tac))
        intro j hj
        apply (spec_ok ..).mpr
        have free : s.values.val[(variableOf keep).val]? = some 0#i32 :=
          List.getElem?_eq_some_iff.mpr ⟨bound,unused⟩
        have same : u.consumed = s.consumed := by rw [post]
        have d := extend_trail s u h (variableOf keep) keep ok.2.2 free
          (by rw [post];exact added) (by rw [post]; exact Vec.set_val_eq ..) same
        exact ⟨⟨d.1,d.2,same⟩,show a.end.val - j.val < a.end.val - a.start.val by scalar_tac⟩
      | Move n =>
        have free := (moved n rfl).2
        have hitNew : n ∈ row.val := by
          apply perm.mem_iff.mp
          obtain ⟨_,k,_,ltK,_,hw,_⟩ := kind
          apply perm.mem_iff.mpr
          rw [hw,getElem!_pos r.val _ ltK]
          exact hr.1.mem_iff.mp (List.getElem_mem _)
        have ok := valid n hitNew
        apply spec_bind (IScalar.neg_step n ok.2.1)
        intro d hd
        obtain ⟨limit,buckets⟩ := destination n d ok free hd
        apply spec_bind (WatchBucket.bucket_correct d limit)
        intro dst key
        obtain ⟨diff,target,inDst,targetEq,capacity⟩ := buckets dst key
        obtain ⟨src,inSrc,sourceEq,low,high,inside⟩ := room
        have len : changed.data.val.length = s.watches.data.val.length := by simp [changed]
        apply spec_bind (relocate_exact sat.Watch.Insts.CoreMarkerCopy changed
          event a.start dst src target inSrc inDst sourceEq targetEq diff low (by omega)
          (by omega) (by rw [len]; exact capacity) (by rfl))
        intro wl _
        apply spec_bind (UScalar.sub_spec (x := a.end) (y := 1#usize) (by scalar_tac))
        intro j hj
        apply (spec_ok ..).mpr
        exact ⟨step_prev s h _ _,show j.val - a.start.val < a.end.val - a.start.val by scalar_tac⟩
    next held =>
      apply spec_bind (UScalar.add_spec (x := a.start) (y := 1#usize) (by scalar_tac))
      intro j hj
      rw [spec_ok]
      exact ⟨⟨h,grows_refl _,rfl⟩,show a.end.val - j.val < a.end.val - a.start.val by scalar_tac⟩
  next empty =>
    rw [spec_ok]
    exact ⟨⟨h,grows_refl _,rfl⟩,fun _ => Nat.le_of_not_lt empty⟩

inductive LongScan {A : Type} (ops : sat.Activity A) (ev : Usize) (lit : I32)
    (initial : Window A) : Window A → Prop where
  | start : LongScan ops ev lit initial initial
  | step {s a u b} (past : LongScan ops ev lit initial (s,a))
      (edge : sat.Search.propagate_watches_loop.body ops ev lit s a = ok (cont (u,b))) :
      LongScan ops ev lit initial (u,b)

def LongReady {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (event : Usize) (lit : I32) :=
  ∃ sp : sat.Span, ∃ h : event.val < s.watches.spans.val.length,
    s.watches.spans.val[event.val] = sp ∧ sp.start.val + sp.len.val ≤ s.watches.data.val.length ∧
    ∀ stop : Usize, stop.val = sp.start.val + sp.len.val →
      ∀ t a, LongScan ops event lit (s,⟨sp.start,stop⟩) (t,a) →
        a.start.val < a.end.val → SlotSafe t event lit a

theorem long_drain {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (event : Usize) (lit : I32) (h : Trail s) (safe : LongReady ops s event lit) :
    sat.Search.propagate_watches ops s event lit ⦃ out => Advances s out.2 ⦄ := by
  obtain ⟨sp,inside,entry,room,valid⟩ := safe
  simp only [sat.Search.propagate_watches, sat.WatchLists.span, Vec.index_slice_index,
    lift,bind_ok,Std.bind_assoc]
  apply spec_bind (Vec.index_usize_spec s.watches.spans event inside)
  intro z hz
  rw [entry] at hz
  subst z
  apply spec_bind (UScalar.add_spec (x := sp.start) (y := UScalar.cast .Usize sp.len)
    (by scalar_tac))
  intro stop eq
  rw [U32.cast_Usize_val_eq] at eq
  unfold sat.Search.propagate_watches_loop
  apply loop.spec_decr_nat (fun p => p.2.end.val - p.2.start.val)
    (fun p => Advances s p.1 ∧ LongScan ops event lit (s,⟨sp.start,stop⟩) p)
  · rintro ⟨t,a⟩ inv
    have adv : Advances s t := inv.1
    apply spec_mono (exposes _ _ (long_step ops t event lit a adv.1 (valid stop eq t a inv.2)))
    rintro out ⟨post,edge⟩
    cases out with
    | done p =>
      obtain ⟨o,u⟩ := p
      have result : Advances t u := post.1
      exact ⟨result.1, grows_trans adv.2.1 result.2.1, result.2.2.trans adv.2.2⟩
    | cont p =>
      obtain ⟨u,b⟩ := p
      have step : Advances t u := post.1
      exact ⟨⟨⟨step.1,grows_trans adv.2.1 step.2.1,step.2.2.trans adv.2.2⟩,
        .step inv.2 edge⟩,post.2⟩
  · exact ⟨⟨h,grows_refl _,rfl⟩,.start⟩

def BinReady {A : Type} (s : sat.Search A) (event : Usize) :=
  ∃ sp : sat.Span, ∃ h : event.val < s.binary.spans.val.length,
    s.binary.spans.val[event.val] = sp ∧
    InBounds s sp.start.val (sp.start.val + sp.len.val) ∧
    ∀ i, sp.start.val ≤ i → i < sp.start.val + sp.len.val →
      ∀ w : sat.Watch, s.binary.data.val[i]? = some w → w.other ≠ 0#i32

theorem binary_advance {A : Type} (ops : sat.Activity A) (s : sat.Search A) (event : Usize)
    (h : Trail s) (okBin : BinReady s event) :
    sat.Search.propagate_binary ops s event ⦃ out => Advances s out.2 ⦄ := by
  obtain ⟨sp,hsp,entry,room,legal⟩ := okBin
  apply spec_mono (binary_exact ops s event sp hsp entry room)
  rintro ⟨o,t⟩ done
  exact complete_valid h done legal

def Progressed {A : Type} (s t : sat.Search A) :=
  Trail t ∧ Grows s t ∧ t.consumed.val = s.consumed.val + 1

def Step {A : Type} (s : sat.Search A) :
    ControlFlow (sat.Search A) (Option Usize × sat.Search A) → Prop
  | .cont t => Progressed s t
  | .done (o,t) => o.isSome ∧ Progressed s t

-- Only addressability, literal encoding and physical slot safety on
-- reached states. No queue progress or propagation outcome is an input.
def Ready {A : Type} (ops : sat.Activity A) (s : sat.Search A) :=
  ∀ (x : Usize) (lit : I32),
    s.log.val[s.consumed.val]? = some x → s.values.val[x.val]? = some lit →
    (magnitude lit).val < 2147483648 ∧
    ∀ (event next : Usize), event.val = WatchBucket.address lit →
      next.val = s.consumed.val + 1 →
      BinReady {s with consumed := next} event ∧
      ∀ t, sat.Search.propagate_binary ops {s with consumed := next} event = ok (none,t) →
        LongReady ops t event lit

theorem advance_queue {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (h : Trail s) (pending : s.consumed.val < s.log.val.length)
    (ready : Ready ops s) :
    sat.Search.propagate_queue_loop.body ops s ⦃ Step s ⦄ := by
  have lt : s.consumed < s.log.len := pending
  simp only [sat.Search.propagate_queue_loop.body,ite_eq_left lt,Vec.index_slice_index]
  apply spec_bind (Vec.index_usize_spec s.log s.consumed pending)
  intro x hx
  have slot : s.log.val[s.consumed.val]? = some x := by rw [getElem?_pos s.log.val _ pending,hx]
  obtain ⟨l,lit,_⟩ := h.2.2 x (List.mem_of_getElem hx.symm)
  obtain ⟨valid,read⟩ := List.getElem?_eq_some_iff.mp lit
  apply spec_bind (Vec.index_usize_spec s.values x valid)
  intro w hw
  subst w
  rw [read]
  obtain ⟨limit,branches⟩ := ready x l slot lit
  apply spec_bind (WatchBucket.bucket_correct _ limit)
  intro event address
  apply spec_bind (UScalar.add_spec (x := s.consumed) (y := 1#usize) (by scalar_tac))
  intro next inc
  have step : next.val = s.consumed.val + 1 := by simpa using inc
  let u := {s with consumed := next}
  have live : Trail u := ⟨show next.val ≤ s.log.val.length by omega,h.2⟩
  obtain ⟨room,long⟩ := branches event next address step
  apply spec_bind (exposes _ _ (binary_advance ops u event live room))
  rintro ⟨result,t⟩ ⟨first,edge⟩
  change Advances u t at first
  have count : t.consumed = next := first.2.2
  cases result with
  | some id =>
    apply (spec_ok ..).mpr
    exact ⟨rfl,first.1,first.2.1,by rw [count,step]⟩
  | none =>
    apply spec_bind (long_drain ops t event l first.1 (long t edge))
    rintro ⟨o,v⟩ second
    change Advances t v at second
    have done : Progressed s v :=
      ⟨second.1,grows_trans first.2.1 second.2.1,by rw [second.2.2,count,step]⟩
    cases o with
    | none => apply (spec_ok ..).mpr; exact done
    | some id => apply (spec_ok ..).mpr; exact ⟨rfl,done⟩

inductive Reach {A : Type} (ops : sat.Activity A) (s : sat.Search A) :
    sat.Search A → Prop where
  | start : Reach ops s s
  | next {t u} (past : Reach ops s t)
      (step : sat.Search.propagate_queue_loop.body ops t = ok (cont u)) : Reach ops s u

-- The measure is the number of unconsumed *slots*, not the current
-- backlog: propagation may append several implications for one event.
theorem queue_drain {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (valid : Trail s)
    (buckets : ∀ t, Reach ops s t → Trail t → Grows s t → s.consumed.val ≤ t.consumed.val →
      t.consumed.val < t.log.val.length → Ready ops t) :
    sat.Search.propagate_queue ops s ⦃ out =>
      Trail out.2 ∧ Grows s out.2 ∧
      s.consumed.val ≤ out.2.consumed.val ∧
      (out.1 = none → out.2.consumed.val = out.2.log.val.length) ∧
      (s.consumed.val < s.log.val.length → s.consumed.val < out.2.consumed.val) ⦄ := by
  unfold sat.Search.propagate_queue sat.Search.propagate_queue_loop
  apply loop.spec_decr_nat (fun t => s.values.val.length - t.consumed.val)
    (fun t => Reach ops s t ∧ Trail t ∧ Grows s t ∧ s.consumed.val ≤ t.consumed.val)
  · intro t h
    obtain ⟨reach,trail,grow,lo⟩ := h
    by_cases work : t.consumed.val < t.log.val.length
    · have top := trail_bound t trail
      rw [← grow.2.1] at top
      apply spec_mono (exposes _ _ (advance_queue ops t trail work (buckets t reach trail grow lo work)))
      rintro r ⟨step,edge⟩
      cases r with
      | cont u =>
        change Progressed t u at step
        obtain ⟨okU,gu,eq⟩ := step
        exact ⟨⟨.next reach edge,okU,grows_trans grow gu,by omega⟩,by omega⟩
      | done out =>
        obtain ⟨id,u⟩ := out
        change id.isSome ∧ Progressed t u at step
        obtain ⟨someId,okU,gu,eq⟩ := step
        refine ⟨okU,grows_trans grow gu,?_,?_,?_⟩
        · change s.consumed.val ≤ u.consumed.val; omega
        · intro no
          change id = none at no
          simp [no] at someId
        · intro _
          change s.consumed.val < u.consumed.val
          omega
    · have stop : ¬t.consumed < t.log.len := work
      simp only [sat.Search.propagate_queue_loop.body,ite_eq_right stop,spec_ok]
      have bound := trail.1
      have len := grow.1.length_le
      exact ⟨trail,grow,lo,fun _ => by omega,fun _ => by omega⟩
  · exact ⟨.start,valid,grows_refl _,Nat.le_refl _⟩

-- Replay complete signed clauses, including every root literal. No root
-- unit is silently dropped: its reason must also appear in the derivation.
abbrev Clause := List Int
structure Link where
  pivot : Int
  reason : Clause
  source : Nat

def holdsClause (v : Int → Prop) (c : Clause) := ∃ l ∈ c, v l

def resolveRow (c : Clause) (link : Link) : Clause :=
  ((c.filter (· != link.pivot)) ++
    (link.reason.filter (· != -link.pivot))).eraseDups

def canResolve (c : Clause) (link : Link) : Bool :=
  link.pivot != 0 && c.contains link.pivot && link.reason.contains (-link.pivot)

def current (top c : Clause) := top.filter fun p => c.contains p

-- TOP lists the complements of the current layer in reverse trail order.
def phase (top : Clause) (prune : Bool) (c : Clause) (link : Link) : Bool :=
  if prune then !top.contains link.pivot else
    match current top c with
    | first :: _ :: _ => link.pivot == first
    | _ => false

def derive (top : Clause) (prune : Bool) (c : Clause) : List Link → Option Clause
  | [] => some c
  | link :: tail =>
    if canResolve c link && phase top prune c link then
      derive top prune (resolveRow c link) tail
    else none

def sameMembers (a b : Clause) :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

def checkLearn (top c : Clause) (steps : List Link) (p : Int) (reduceSteps : List Link)
    (learned : Clause) : Bool := Id.run do
  let some cut := derive top false c steps | return false
  if current top cut != [p] then return false
  let some row := derive top true cut reduceSteps | return false
  return learned.head? == some p && current top learned == [p] &&
    learned.eraseDups == learned && sameMembers row learned

theorem resolution_sound (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x))
    (c : Clause) (link : Link) (old : holdsClause v c) (why : holdsClause v link.reason) :
    holdsClause v (resolveRow c link) := by
  obtain ⟨l,hl,sat⟩ := old
  obtain ⟨r,hr,yes⟩ := why
  by_cases pivot : l = link.pivot
  · have diff : r ≠ -link.pivot := by
      intro eq
      exact coherent l sat (by rw [pivot,← eq]; exact yes)
    exact ⟨r, by simp [resolveRow,hr,diff],yes⟩
  · exact ⟨l, by simp [resolveRow,hl,pivot],sat⟩

theorem derive_sound (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x))
    (top c : Clause) (prune : Bool) (steps : List Link) (row : Clause)
    (original : holdsClause v c) (reasons : ∀ x ∈ steps, holdsClause v x.reason)
    (accepted : derive top prune c steps = some row) : holdsClause v row := by
  induction steps generalizing c with
  | nil =>
    simp [derive] at accepted
    exact accepted ▸ original
  | cons l tail ih =>
    rw [derive] at accepted
    split at accepted
    · exact ih _ (resolution_sound v coherent c l original (reasons l (List.mem_cons_self ..)))
        (fun x hx => reasons x (List.mem_cons_of_mem _ hx)) accepted
    · contradiction

theorem first_stop (top c : Clause) (l : Link) (steps : List Link) (cut : Clause)
    (continues : derive top false c (l :: steps) = some cut) :
    ∃ q tail, current top c = l.pivot :: q :: tail := by
  rw [derive] at continues
  split at continues
  next allowed =>
    simp only [Bool.and_eq_true] at allowed
    have gate := allowed.2
    simp only [phase,Bool.false_eq_true,ite_false] at gate
    split at gate
    next first second rest shapes =>
      rw [shapes,eq_of_beq gate]
      exact ⟨second,rest,rfl⟩
    next => contradiction
  next => contradiction

theorem learned_sound (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x))
    (top c : Clause) (steps : List Link) (p : Int) (pruned : List Link) (learned : Clause)
    (original : holdsClause v c)
    (reasons : ∀ x ∈ steps ++ pruned, holdsClause v x.reason)
    (accepted : checkLearn top c steps p pruned learned = true) :
    holdsClause v learned ∧ learned.head? = some p ∧ current top learned = [p] ∧
    ∃ cut, derive top false c steps = some cut ∧ current top cut = [p] := by
  unfold checkLearn at accepted
  cases hc : derive top false c steps with
  | none => simp [hc] at accepted
  | some cut =>
    cases hr : derive top true cut pruned with
    | none => simp [hc,hr] at accepted
    | some row =>
      by_cases onlyOne : current top cut = [p]
      · simp [hc,onlyOne,hr,sameMembers] at accepted
        have mid := derive_sound v coherent top c false steps cut original
          (fun x h => reasons x (List.mem_append_left _ h)) hc
        have last := derive_sound v coherent top cut true pruned row mid
          (fun x h => reasons x (List.mem_append_right _ h)) hr
        obtain ⟨lit,mem,h⟩ := last
        exact ⟨⟨lit,by grind,h⟩,accepted.1,accepted.2.1,cut,rfl,onlyOne⟩
      · simp [hc,onlyOne] at accepted

def located (db : Array Clause) (idx : Nat) (c : Clause) :=
  match db[idx]? with
  | none => false
  | some stored => stored == c

def models (v : Int → Prop) (db : Array Clause) :=
  ∀ clause ∈ db, holdsClause v clause

theorem located_sound {v : Int → Prop} {db : Array Clause} (valid : models v db)
    {idx : Nat} {c : Clause} (hit : located db idx c = true) : holdsClause v c := by
  unfold located at hit
  split at hit
  next => contradiction
  next stored read =>
    obtain ⟨i,eq⟩ := Array.getElem?_eq_some_iff.mp read
    exact (eq_of_beq hit) ▸ valid stored (Array.mem_of_getElem eq)

def accept (db : Array Clause) (top c : Clause) (idx : Nat) (steps : List Link)
    (p : Int) (prune : List Link) (row : Clause) : Bool :=
  located db idx c && (steps ++ prune).all (fun l => located db l.source l.reason) &&
    checkLearn top c steps p prune row

theorem insert_exact (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x))
    (db : Array Clause) (top c : Clause) (idx : Nat) (steps : List Link)
    (p : Int) (prune : List Link) (row : Clause)
    (verified : accept db top c idx steps p prune row = true) :
    models v (db.push row) ↔ models v db := by
  simp only [accept, Bool.and_eq_true,List.all_eq_true] at verified
  obtain ⟨⟨initial,links⟩,checked⟩ := verified
  constructor
  · intro all r member
    exact all r (by simp [member])
  · intro original r member
    have learned := learned_sound v coherent top c steps p prune row
      (located_sound original initial) (fun x hx => located_sound original (links x hx)) checked
    simp at member
    rcases member with mem|eq
    · exact original r mem
    · exact eq.symm ▸ learned.1

inductive Session : Array Clause → Array Clause → Prop where
  | start (db) : Session db db
  | append {base db top c idx links p prune row}
      (past : Session base db) (pass : accept db top c idx links p prune row = true) :
      Session base (db.push row)

theorem learning_chain (v : Int → Prop) (coherent : ∀ x, v x → ¬v (-x))
    {base final : Array Clause} (steps : Session base final) :
    models v final ↔ models v base := by
  induction steps with
  | start => rfl
  | append _ pass ih => exact (insert_exact v coherent _ _ _ _ _ _ _ _ pass).trans ih

theorem derive_order (top c : Clause) (ls : List Link) (out : Clause)
    (ok : derive top false c ls = some out) :
    ∀ pre l post, ls = pre ++ l :: post →
      ∃ mid q tail, derive top false c pre = some mid ∧
        current top mid = l.pivot :: q :: tail := by
  intro pre
  induction pre generalizing c ls with
  | nil =>
    intro l post eq
    subst ls
    obtain ⟨q,r,h⟩ := first_stop top c l post out ok
    exact ⟨c,q,r,rfl,h⟩
  | cons a rest ih =>
    intro l post eq
    subst ls
    rw [List.cons_append,derive] at ok
    split at ok
    next pass =>
      obtain ⟨mid,q,tail,path,chosen⟩ := ih _ _ ok l post rfl
      refine ⟨mid,q,tail,?_,chosen⟩
      rw [derive,ite_eq_left pass]
      exact path
    next => contradiction

structure Cert where
  top : Clause := []
  initial : Clause := []
  idx : Nat := 0
  steps : List Link := []
  asserting : Option Int := none
  reductions : List Link := []

-- Trace metadata is distinct from truth assignment and contains the
-- original position, decision level, and one-based cause (0 = decision).
structure Entry where
  lit : Int
  level : Nat
  reason : Nat
  rank : Nat
deriving Inhabited

def falseIn (values : Array Entry) (l : Int) : Bool :=
  l != 0 && values[l.natAbs]?.any (fun entry => entry.lit == -l)

def checkPush (db : Array Clause) (values : Array Entry) (depth : Nat) (e : Entry) : Bool :=
  e.lit != 0 && values[e.lit.natAbs]?.any (fun old => old.lit == 0) &&
  if e.reason == 0 then e.level == depth + 1
  else e.level == depth && db[e.reason-1]?.any fun row =>
    row.contains e.lit && row.all fun l => l == e.lit || falseIn values l

def frontier (trail : Array Entry) (depth : Nat) : Clause := Id.run do
  let mut top := []
  let mut i := trail.size
  for _ in [:trail.size] do
    i := i - 1
    let e := trail[i]!
    if e.level != depth then break
    top := (-e.lit) :: top
  return top.reverse

structure Pick where
  pivot : Int
  cursor : Nat
  left : Nat
  source : Nat
deriving Inhabited

def legalReason (values : Array Entry) (link : Link) : Bool :=
  let entry := values[link.pivot.natAbs]?.getD default
  entry.reason == link.source + 1 && entry.lit == -link.pivot &&
  link.reason.all fun l => l == -link.pivot ||
    (falseIn values l && values[l.natAbs]!.rank < entry.rank)

-- Compare each actual production pop to a fresh scan of the independently
-- resolved signed clause. All lower-level and root steps also need a cause.
def matchesRun (values : Array Entry) (picks : Array Pick) (c : Cert)
    (head : Int) (row : Clause) (back : Nat) : Bool := Id.run do
  if picks.size != c.steps.length + 1 || !c.initial.all (falseIn values) then return false
  let mut cut := c.initial
  let mut source := c.idx
  let mut j := 0
  for step in c.steps.reverse do
    let actual := picks[j]!
    if !legalReason values step || actual.pivot != step.pivot ||
        actual.source != source || actual.cursor != values[step.pivot.natAbs]!.rank ||
        actual.left + 1 != (current c.top cut).length || actual.left == 0 then return false
    source := step.source
    cut := resolveRow cut step
    j := j+1
  let last := picks[j]!
  if last.source != source || last.pivot != head || last.left != 0 ||
      last.cursor != values[head.natAbs]!.rank || current c.top cut != [head] then return false
  for step in c.reductions.reverse do
    if !legalReason values step then return false
  if !row.all (falseIn values) then return false
  let levels := row.tail.map fun l => values[l.natAbs]!.level
  return levels.foldl max 0 == back && levels.head?.getD 0 == back


-- A satisfied clause or a clause with two free variables cannot force a
-- propagation. Rows have already passed duplicate and tautology checks.
def quiet (values : Array Entry) : Clause → Bool
  | [] => false
  | l :: rest =>
    let value := values[l.natAbs]!.lit
    if value == l then true
    else if value == 0 then rest.any fun a => !falseIn values a
    else quiet values rest

-- A blocker may be stale. A miss orients the false watch at index
-- one, then chooses exactly the first non-false replacement.
def revisit (values : Array Entry) (row : Clause) (lit other hit : Int) : Option Clause := do
  let a :: b :: rest := row | none
  guard (!rest.isEmpty && (a == -lit || b == -lit) && row.contains other)
  guard (falseIn values (-lit))
  let blocked := values[other.natAbs]!.lit == other
  guard (hit == if blocked then 1 else 0)
  if blocked then return row
  let keep := if a == -lit then b else a
  let oriented := keep :: -lit :: rest
  if values[keep.natAbs]!.lit == keep then return oriented
  let k := rest.findIdx (fun x => !falseIn values x)
  return if k < rest.length then oriented.swap 1 (k+2) else oriented

def occurrences (byVar : Array (List Clause)) (row : Clause) :=
  row.foldl (fun idx l => idx.modify l.natAbs (row :: ·)) byVar

-- Reconstruct the lower-level tail in first-visit order. The pivot has
-- already been marked, so a visit to its opposite sign must be skipped.
def initialTail (values : Array Entry) (depth : Nat) (c : Cert) : Clause :=
  let visited := c.initial ++ c.steps.reverse.flatMap Link.reason
  (visited.filter fun l =>
    let n := values[l.natAbs]!.level
    0 < n && n < depth).eraseDups

def removable (db : Array Clause) (values : Array Entry) (l : Int) (later : Clause) :=
  let src := values[l.natAbs]!.reason
  src != 0 && db[src-1]?.any fun reason => reason.all fun a =>
    a.natAbs == l.natAbs || values[a.natAbs]!.level == 0 || later.contains a

-- Unvisited lower-level literals are exactly the remaining marks. Use
-- the signed cause and swap only when the maximum increases strictly.
def minimize (db : Array Clause) (values : Array Entry) :
    Clause → Array Int → Nat → Array Int × Nat
  | [], row, back => (row,back)
  | l :: rest, row, back =>
    if removable db values l rest then minimize db values rest row back
    else
      let level := values[l.natAbs]!.level
      let next := row.push l
      if level > back then minimize db values rest (next.swapIfInBounds 1 row.size) level
      else minimize db values rest next back

def replayCert (path : String) : IO Unit := do
  let mut c : Cert := {}
  let mut db : Array Clause := #[]
  let mut inputs : Array Clause := #[]
  let mut trail : Array Entry := #[]
  let mut values : Array Entry := #[]
  let mut picks : Array Pick := #[]
  let mut byVar : Array (List Clause) := #[]
  let mut dirty : List Clause := []
  let mut pre : Clause := []
  let mut roots : List (Int × Nat) := []
  let mut rawLeft := 0
  let mut emptyLast := false
  let mut failed := 0
  let mut sawEmpty := false
  let mut sawOpposite := false
  let mut remaining := 0
  let mut initialized := false
  let mut depth := 0
  let mut pending : Clause := []
  let mut back : Option Nat := none
  let mut required : Option (Int × Nat) := none
  let mut rewound := false
  let mut count := 0
  let mut pivots := 0
  let mut eliminated := 0
  let mut assigned := 0
  for line in ← IO.FS.lines path do
    let tag :: args := line.splitOn " " | throw (IO.userError "missing tag")
    let some ns := args.mapM String.toInt? | throw (IO.userError "bad signed literal")
    if ns.isEmpty && tag != "INPUT" then throw (IO.userError "missing event arguments")
    if ["INPUT","ROW","PRE","TOP","START","RESOLVE","ASSERT","REDUCE","LEARN","PUBLISHED"].contains tag &&
       ns.contains 0 then throw (IO.userError "zero literal or index")
    if (emptyLast && tag != "EMPTY") || (!roots.isEmpty && tag != "PUSH") ||
        (rawLeft != 0 && tag != "INPUT") || (remaining != 0 && tag != "ROW") ||
        (required.isSome && tag != "PUSH") ||
        (!pending.isEmpty && tag != (if rewound then "PUBLISHED" else "REWIND")) ||
        (!picks.isEmpty && c.top.isEmpty &&
          (if pre.isEmpty then tag != "PICK" && tag != "PRE" else tag != "TOP")) then
      throw (IO.userError "interrupted event sequence")
    if ["START","RESOLVE","REDUCE"].contains tag then
      let pos := if tag == "START" then 0 else 1
      unless ns.length > pos+1 && ns[pos]!.toNat > 0 do throw (IO.userError "bad database index")
    match tag, ns with
    | "INIT", [size,n] =>
      unless c.top.isEmpty && size > 0 && n ≥ 0 && (initialized || values.isEmpty) do
        throw (IO.userError "invalid session start")
      values := Array.replicate size.toNat default
      byVar := Array.replicate size.toNat []
      dirty := []
      rawLeft := n.toNat
      inputs := #[]
      trail := #[]
      initialized := false
      depth := 0
    | "INPUT", _ =>
      unless rawLeft > 0 && ns.all (fun l => l.natAbs < values.size) do
        throw (IO.userError "invalid original row")
      rawLeft := rawLeft - 1
      emptyLast := ns.isEmpty
      if !ns.any (fun l => ns.contains (-l)) then inputs := inputs.push ns
    | "EMPTY", [0] =>
      unless !initialized && emptyLast && rawLeft == 0 do throw (IO.userError "spurious empty clause")
      failed := failed+1
      sawEmpty := true
      emptyLast := false
      values := #[]
    | "OPPOSE", [l] =>
      unless !initialized && !values.isEmpty && l != 0 && inputs.back?.any (sameMembers [l]) &&
          inputs.any (sameMembers [-l]) do throw (IO.userError "missing opposite units")
      failed := failed+1
      sawOpposite := true
      inputs := #[]
      values := #[]
    | "BASE", [size] =>
      unless !values.isEmpty && !initialized && size == Int.ofNat inputs.size do
        throw (IO.userError "base size mismatch")
      remaining := size.toNat
      db := #[]
      initialized := true
    | "ROW", _ =>
      unless remaining > 0 && ns.eraseDups == ns && ns.mergeSort == ns && sameMembers inputs[db.size]! ns do
        throw (IO.userError "base row mismatch")
      byVar := occurrences byVar ns
      dirty := ns :: dirty
      db := db.push ns
      remaining := remaining - 1
      if remaining == 0 then
        -- prepare records each distinct unit immediately, using the first
        -- source id. Reconstruct the exact order independently of PUSH.
        let mut fixed := Array.replicate values.size (0 : Int)
        for i in [:db.size] do
          if let [l] := db[i]! then
            let old := fixed[l.natAbs]!
            if old == -l then throw (IO.userError "inconsistent successful base")
            if old == 0 then
              fixed := fixed.set! l.natAbs l
              roots := (l,i+1) :: roots
        roots := roots.reverse
    | "WATCH", [idx,lit,other,hit] =>
      unless initialized && c.top.isEmpty && idx ≥ 0 && lit != 0 && other != 0 do
        throw (IO.userError "invalid watch event")
      let some row := db[idx.toNat]? | throw (IO.userError "watch outside database")
      let some next := revisit values row lit other hit | throw (IO.userError "invalid watch heads")
      db := db.set! idx.toNat next
    | "RUN", [first,lev,stride,n] =>
      unless initialized && c.top.isEmpty && required.isNone && stride.natAbs == 1 &&
          n ≥ 2 && n.toNat ≤ values.size && lev.toNat == depth+1 do
        throw (IO.userError "bad decision run")
      for k in [:n.toNat] do
        let l := first + stride * Int.ofNat k
        let e := Entry.mk l (lev.toNat+k) 0 trail.size
        unless checkPush db values depth e do throw (IO.userError "bad repeated decision")
        unless dirty.all (quiet values) do throw (IO.userError "decision before propagation")
        dirty := byVar[l.natAbs]!
        values := values.set! l.natAbs e
        trail := trail.push e
        depth := e.level
        assigned := assigned + 1
    | "PUSH", [l,d,r] =>
      let e := Entry.mk l d.toNat r.toNat trail.size
      unless initialized && c.top.isEmpty && d ≥ 0 && r ≥ 0 && checkPush db values depth e do
        throw (IO.userError s!"invalid assignment {line}")
      if let (root,source) :: rest := roots then
        unless l == root && e.reason == source && d == 0 do
          throw (IO.userError "lost initial unit")
        roots := rest
      if let some (a,idx) := required then
        unless l == a && e.reason == idx do throw (IO.userError "missing assertion after learning")
      required := none
      if r == 0 then
        unless dirty.all (quiet values) do throw (IO.userError "decision before propagation")
        dirty := []
      dirty := byVar[l.natAbs]! ++ dirty
      values := values.set! l.natAbs e
      trail := trail.push e
      depth := e.level
      assigned := assigned + 1
    | "REWIND", [toLevel,n] =>
      unless initialized && (c.top.isEmpty || !pending.isEmpty) && toLevel ≥ 0 &&
          toLevel.toNat ≤ depth && n ≥ 0 && n.toNat ≤ trail.size do
        throw (IO.userError "invalid backjump")
      if !pending.isEmpty then
        unless back == some toLevel.toNat do throw (IO.userError "wrong learned jump")
        rewound := true
      while trail.size > n.toNat do
        let e := trail.back!
        if e.level ≤ toLevel.toNat then throw (IO.userError "lost retained assignment")
        dirty := byVar[e.lit.natAbs]! ++ dirty
        values := values.set! e.lit.natAbs default
        trail := trail.pop
      depth := toLevel.toNat
      unless (trail.back?.map Entry.level).getD 0 == depth do
        throw (IO.userError "inconsistent retained depth")
    | "PICK", [l,i,left,src] =>
      unless initialized && c.top.isEmpty && l != 0 && i ≥ 0 && left ≥ 0 && src > 0 &&
          i.toNat < trail.size && trail[i.toNat]!.lit == -l && trail[i.toNat]!.level == depth &&
          picks.back?.all (fun prior => prior.cursor > i.toNat && prior.left > 0) do
        throw (IO.userError "incorrect production pivot")
      picks := picks.push ⟨l,i.toNat,left.toNat,src.toNat-1⟩
    | "PRE", _ =>
      unless pre.isEmpty && picks.back?.any (fun x => x.left == 0) do
        throw (IO.userError "missing final pivot")
      pre := ns
    | "TOP", _ =>
      unless initialized && c.top.isEmpty && depth > 0 && ns == frontier trail depth &&
          ns.eraseDups == ns && (ns.map Int.natAbs).eraseDups == ns.map Int.natAbs do
        throw (IO.userError "top does not match trail")
      c := { top := ns }
    | "START", slot :: row =>
      unless !c.top.isEmpty && c.initial.isEmpty && row.all (falseIn values) do
        throw (IO.userError "not a conflicting clause")
      c := { c with initial := row, idx := slot.toNat - 1 }
    | "RESOLVE", p :: slot :: rs =>
      unless !c.initial.isEmpty && c.asserting.isNone do throw (IO.userError "bad pivot phase")
      c := { c with steps := ⟨p,rs,slot.toNat - 1⟩ :: c.steps }
      pivots := pivots + 1
    | "ASSERT", [p] =>
      unless !c.initial.isEmpty && c.asserting.isNone do throw (IO.userError "bad assertion")
      c := { c with asserting := some p }
    | "BACK", [d] =>
      unless c.asserting.isSome && back.isNone && d ≥ 0 && d.toNat < depth do
        throw (IO.userError "invalid assertion depth")
      back := some d.toNat
    | "REDUCE", p :: slot :: rs =>
      unless c.asserting.isSome && back.isSome do throw (IO.userError "bad reduction phase")
      c := { c with reductions := ⟨p,rs,slot.toNat - 1⟩ :: c.reductions }
      eliminated := eliminated + 1
    | "LEARN", slot :: row =>
      let some p := c.asserting | throw (IO.userError "missing assertion")
      let some jump := back | throw (IO.userError "missing backjump")
      unless slot = Int.ofNat (db.size + 1) && accept db c.top c.initial c.idx c.steps.reverse p c.reductions.reverse row &&
          matchesRun values picks c p row jump do
        throw (IO.userError s!"derivation {count} rejected at {line}")
      let low := initialTail values depth c
      unless pre == p :: low do throw (IO.userError "different pre-minimization tail")
      let (compacted,level) := minimize db values low #[p] 0
      unless compacted.toList == row && level == jump do
        throw (IO.userError "noncanonical minimization")
      pending := row
    | "PUBLISHED", slot :: row =>
      unless rewound && !pending.isEmpty && slot = Int.ofNat (db.size + 1) && row == pending do
        throw (IO.userError "learned row differs from the inserted row")
      byVar := occurrences byVar row
      dirty := row :: dirty
      pre := []
      db := db.push row
      required := some (row.head!, db.size)
      pending := []
      picks := #[]
      back := none
      rewound := false
      c := {}
      count := count + 1
    | _, _ => throw (IO.userError s!"malformed derivation {line}")
  if count == 0 || !sawEmpty || !sawOpposite || !roots.isEmpty || emptyLast || !initialized || !c.top.isEmpty || remaining != 0 || !pending.isEmpty ||
      !picks.isEmpty || rawLeft != 0 || required.isSome then throw (IO.userError "incomplete conflict trace")
  IO.println s!"> INFO: [resolution] {path} learned={count} pivots={pivots} reductions={eliminated} assignments={assigned} rejected_bases={failed}"

-- Decimal source numbers and fixed-width internal counters are different.
theorem natural_width (bits : Usize) (sign : Bool) (room : bits.val < Usize.max) :
    elab.natural_width bits sign ⦃ n =>
      n.val = max 32 (bits.val + if sign then 1 else 0) ⦄ := by
  unfold elab.natural_width
  split
  next low =>
    rw [spec_ok]
    cases sign <;> scalar_tac
  next high =>
    split
    next yes =>
      apply spec_mono (UScalar.add_spec (x := bits) (y := 1#usize) (by scalar_tac))
      intro n eq
      scalar_tac
    next no =>
      rw [spec_ok]
      scalar_tac

-- A label strictly greater than all earlier labels cannot be shadowed.
-- Duplicates and arbitrary ordering still use first-match semantics.
def arm (label selector : Nat) (past : List Nat) : Bool :=
  if past.all (· < label) then selector == label
  else (selector == label) && !past.contains selector

theorem arm_priority (label selector : Nat) (past : List Nat) :
    arm label selector past = true ↔ selector = label ∧ selector ∉ past := by
  unfold arm
  split
  next latest =>
    simp only [List.all_eq_true, decide_eq_true_eq] at latest
    simp only [beq_iff_eq]
    exact ⟨fun eq => ⟨eq,fun mem => (Nat.ne_of_lt (latest _ mem)) eq⟩,And.left⟩
  next => simp

-- The threshold is itself exactly representable in binary64.
set_option exponentiation.threshold 4096 in
theorem threshold_bits :
    units 5953594944729471431 = 8843436600416711 * 2^(246+1074) := by decide +kernel

theorem units_strict (a b : Nat) (lt : a < b) : units a < units b := by
  let e := a / 2^52
  let f := b / 2^52
  let x := a % 2^52
  let y := b % 2^52
  have xa : x < 2^52 := Nat.mod_lt _ (by decide)
  have yb : y < 2^52 := Nat.mod_lt _ (by decide)
  have aa : x + 2^52 * e = a := Nat.mod_add_div ..
  have bb : y + 2^52 * f = b := Nat.mod_add_div ..
  change (if e = 0 then x else (2^52+x)*2^(e-1)) <
    (if f = 0 then y else (2^52+y)*2^(f-1))
  by_cases he : e = f
  · have xy : x < y := by omega
    rw [he]
    split
    · exact xy
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · have ef : e < f := by omega
    rw [ite_eq_right (show f ≠ 0 by omega)]
    have last : 2^52 * 2^(f-1) ≤ (2^52+y)*2^(f-1) := Nat.mul_le_mul_right _ (by omega)
    apply lt_of_lt_of_le _ last
    split
    next zero =>
      exact lt_of_lt_of_le xa (Nat.le_mul_of_pos_right _ (by positivity))
    next pos =>
      have top : 2^52 + x < 2^52 * 2 := by omega
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right top (by positivity))
      rw [Nat.mul_assoc, ← Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem unique_bits (a b : Nat) : units a = units b ↔ a = b := by
  constructor
  · intro eq
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun h => (units_strict b a h).ne eq.symm))
      (Nat.le_of_not_lt (fun h => (units_strict a b h).ne eq))
  · exact congrArg units

theorem threshold_order (bits : Nat) : above64 (units bits) = true ↔ 5953594944729471431 < bits := by
  unfold above64
  rw [decide_eq_true_eq,← threshold_bits]
  refine ⟨fun h => ?_, units_strict _ _⟩
  by_contra bad
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt bad) with e | e
  · rw [e] at h
    exact (Nat.lt_irrefl _) h
  · exact (units_strict _ _ e).not_ge (Nat.le_of_lt h)

-- A running maximum is sufficient to implement the universal guard.
def Maximum (past : List Nat) (m : Option Nat) :=
  match m with
  | none => past = []
  | some v => v ∈ past ∧ ∀ x ∈ past, x ≤ v

def larger (m : Option Nat) (next : Nat) :=
  match m with
  | none => true
  | some x => decide (x < next)

theorem maximum_step (past : List Nat) (m : Option Nat) (next : Nat)
    (h : Maximum past m) :
    Maximum (next :: past) (if larger m next then some next else m) ∧
    (larger m next = true ↔ ∀ x ∈ past, x < next) := by
  cases m with
  | none =>
    change past = [] at h
    simp [h,Maximum,larger]
  | some v =>
    obtain ⟨mem,high⟩ := h
    by_cases gt : v < next
    · simp [larger,gt,Maximum]
      exact ⟨fun x hx => Nat.le_trans (high x hx) gt.le,fun x hx => Nat.lt_of_le_of_lt (high x hx) gt⟩
    · simp [larger,gt,Maximum,mem,Nat.le_of_not_lt gt]
      exact ⟨high,v,mem,Nat.le_of_not_lt gt⟩

-- Join the actual arithmetic stream to the learned rows. A missing
-- insertion in one conflict cannot be made up by an extra one later.
def verifyCounts (scores cert : String) : IO Unit := do
  let mut lengths := #[]
  let mut words : Array (List Int) := #[]
  let mut reasons := 0
  let mut capacity := 0
  let mut widths : Array Nat := #[]
  let mut members : Array (List Nat) := #[]
  let mut marked : List Nat := []
  let mut backs : Array Nat := #[]
  for line in ← IO.FS.lines cert do
    let parts := line.splitOn " "
    match parts.head? with
    | some "INIT" =>
      let some n := parts[1]?.bind String.toNat? | throw (IO.userError "missing capacity")
      capacity := n
    | some "PRE" =>
      let some xs := parts.tail.mapM String.toInt? | throw (IO.userError "bad PRE")
      marked := xs.map Int.natAbs
    | some "BACK" =>
      let some n := parts[1]?.bind String.toNat? | throw (IO.userError "bad BACK")
      backs := backs.push n
    | some "RESOLVE" =>
      let some p := parts[1]?.bind String.toInt? | throw (IO.userError "bad resolver")
      marked := p.natAbs :: marked
      reasons := reasons + 1
    | some "LEARN" =>
      let some row := (parts.drop 2).mapM String.toInt? | throw (IO.userError "bad row literal")
      members := members.push marked
      widths := widths.push capacity
      words := words.push row
      lengths := lengths.push (reasons, row.length)
      reasons := 0
    | _ => pure ()
  let mut conflicts := 0
  let mut touched : List Nat := []
  let mut slots := 0
  let mut adds := 0
  let mut expected := 0
  let mut inserted := 0
  let mut growth := false
  let mut needed := 0
  let mut scaled := 0
  let mut inserting := false
  let mut slot : Option Nat := none
  for line in ← IO.FS.lines scores do
    let tag :: args := line.splitOn " " | throw (IO.userError "empty score event")
    match tag with
    | "SLOT" =>
      let some [x] := args.mapM String.toNat? | throw (IO.userError "bad SLOT")
      unless x > 0 && x < widths[conflicts]?.getD 0 && !touched.contains x do
        throw (IO.userError "invalid activity index")
      touched := x :: touched
      slots := slots + 1
    | "ADD" => adds := adds + 1
    | "EXPECT" => expected := expected + 1
    | "UIP" =>
      let some [steps,reduced,size,jump] := args.mapM String.toNat? | throw (IO.userError "bad UIP")
      let some vars := members[conflicts]? | throw (IO.userError "missing marks")
      unless backs[conflicts]? == some jump && vars.length == slots &&
          vars.all touched.contains && touched.all vars.contains do
        throw (IO.userError "activity or jump disagrees with derivation")
      touched := []
      unless lengths[conflicts]? == some (steps,size) && !growth && inserted == 0 &&
          slots == steps + reduced + size && adds == slots && expected == adds do
        throw (IO.userError s!"invalid conflict length at {conflicts}")
      inserted := size
    | "GROW" =>
      unless inserted > 0 && !growth do throw (IO.userError "bad growth order")
      let some [_,next] := args.mapM String.toNat? | throw (IO.userError "bad growth")
      let some n := widths[conflicts]? | throw (IO.userError "missing width")
      unless n > 0 do throw (IO.userError "invalid capacity")
      needed := if Propagation.units next > 8843436600416711 * 2^(246+1074) then n else 0
      scaled := 0
      inserting := false
      growth := true
    | "INDEX" =>
      let some [x] := args.mapM String.toNat? | throw (IO.userError "bad score index")
      unless slot.isNone do throw (IO.userError "duplicate score index")
      slot := some x
    | "SCALE" =>
      unless growth && !inserting && slot == some scaled && scaled < needed do
        throw (IO.userError "scale outside threshold crossing")
      scaled := scaled + 1
      slot := none
    | "INSERT" =>
      inserting := true
      unless growth && inserted > 0 && scaled == needed do throw (IO.userError "unexpected insert")
      let some row := words[conflicts]? | throw (IO.userError "missing learned row")
      let some l := row[row.length-inserted]? | throw (IO.userError "bad insertion offset")
      unless slot == some l.natAbs do throw (IO.userError "insertion index mismatch")
      slot := none
      inserted := inserted - 1
    | "BUMP" =>
      unless growth && inserted == 0 && scaled == needed && slot.isNone do throw (IO.userError "missing insert")
      conflicts := conflicts + 1
      growth := false
      adds := 0
      slots := 0
      expected := 0
    | _ => pure ()
  unless conflicts == lengths.size && slots == 0 && adds == 0 && expected == 0 && !growth && slot.isNone do
    throw (IO.userError "incomplete conflict stream")
  IO.println s!"> INFO: [accounting] {scores} conflicts={conflicts}"

def verifyFiles (root : String) : IO Unit := do
  replayCert (root ++ ".cert")
  Propagation.replay (root ++ ".scores")
  verifyCounts (root ++ ".scores") (root ++ ".cert")

#print axioms grows_refl
#print axioms grows_trans
#print axioms trail_bound
#print axioms extend_trail
#print axioms visited_valid
#print axioms complete_valid
#print axioms row_fetch
#print axioms exposes
#print axioms step_prev
#print axioms long_step
#print axioms long_drain
#print axioms binary_advance
#print axioms advance_queue
#print axioms queue_drain
#print axioms resolution_sound
#print axioms derive_sound
#print axioms first_stop
#print axioms learned_sound
#print axioms located_sound
#print axioms insert_exact
#print axioms learning_chain
#print axioms derive_order
#print axioms natural_width
#print axioms arm_priority
#print axioms threshold_bits
#print axioms units_strict
#print axioms unique_bits
#print axioms threshold_order
#print axioms maximum_step

#eval verifyFiles "../ordered/rust"
#eval verifyFiles "../ordered/rattle"

end Chain
