import test_binary_session

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace LongBucket
open CDCLSource SearchChain Propagation Translation Reachable Chain Analysis Incremental Rollback BinarySession alloc.vec

-- The invariant is about the contents of the unread interval, not
-- about how the generated loop evaluates on an intermediate state.
def Held {A : Type} (s : sat.Search A) (lo hi : Nat) :=
  hi ≤ s.watches.data.val.length ∧
  ∀ i, lo ≤ i → i < hi → ∃ w : sat.Watch,
    s.watches.data.val[i]? = some w ∧ s.values.val[(addr w).val]? = some w.other

def Moves {A : Type} (s : sat.Search A) (a : Interval) :
    ControlFlow (Window A) (Option Usize × sat.Search A) → Prop
  | .done x => x = (none,s) ∧ a.end.val ≤ a.start.val
  | .cont x => x.1 = s ∧ x.2.start.val = a.start.val+1 ∧ x.2.end = a.end

theorem held_step {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (event : Usize) (l : I32) (a : Interval) (h : Held s a.start.val a.end.val) :
    sat.Search.propagate_watches_loop.body ops event l s a ⦃ Moves s a ⦄ := by
  simp only [sat.Search.propagate_watches_loop.body,Vec.index_slice_index,
    Vec.index_mut_slice_index,lift,bind_ok]
  split
  next active =>
    obtain ⟨w,slot,hit⟩ := h.2 a.start.val le_rfl active
    obtain ⟨ok,read⟩ := List.getElem?_eq_some_iff.mp slot
    apply spec_bind (Vec.index_usize_spec s.watches.data a.start ok)
    intro x hx
    rw [read] at hx
    subst x
    simp only [unsigned_abs_correct,bind_ok]
    obtain ⟨inside,other⟩ := List.getElem?_eq_some_iff.mp hit
    apply spec_bind (Vec.index_usize_spec s.values _ inside)
    intro b hb
    rw [other] at hb
    subst b
    split
    next ne => exact False.elim ((bne_iff_ne.mp ne) rfl)
    next =>
      apply spec_bind (UScalar.add_spec (x := a.start) (y := 1#usize) (by scalar_tac))
      intro j eq
      exact (spec_ok ..).mpr ⟨rfl,by simpa using eq,rfl⟩
  next stop =>
    exact (spec_ok ..).mpr ⟨rfl,le_of_not_gt stop⟩

theorem held_suffix {A : Type} {s : sat.Search A} {a b : Interval}
    (h : Held s a.start.val a.end.val)
    (le : a.start.val ≤ b.start.val) (eq : b.end = a.end) :
    Held s b.start.val b.end.val := by
  rw [eq]
  exact ⟨h.1,fun i start stop => h.2 i (le_trans le start) stop⟩

theorem scan_closed {A : Type} {ops : sat.Activity A} {event : Usize} {l : I32}
    {s : sat.Search A} {a : Interval} (h : Held s a.start.val a.end.val)
    {out : Window A} (path : LongScan ops event l (s,a) out) :
    out.1 = s ∧ a.start.val ≤ out.2.start.val ∧ out.2.end = a.end ∧
    Held out.1 out.2.start.val out.2.end.val := by
  induction path with
  | start => exact ⟨rfl,le_rfl,rfl,h⟩
  | @step t b u c _ edge ih =>
    obtain ⟨prior,le,eq,covered⟩ := ih
    have body := held_step ops t event l b covered
    rw [edge,spec_ok] at body
    change u = t ∧ c.start.val = b.start.val+1 ∧ c.end = b.end at body
    change t = s at prior
    change a.start.val ≤ b.start.val at le
    change b.end = a.end at eq
    have same := body.1.trans prior
    have low : a.start.val ≤ c.start.val := by rw [body.2.1]; omega
    have high := body.2.2.trans eq
    refine ⟨same,low,high,?_⟩
    change Held u c.start.val c.end.val
    rw [same]
    exact held_suffix (a := a) (b := c) h low high

theorem long_ready {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (event : Usize) (l : I32) (nz : l.val ≠ IScalar.min .I32)
    (sp : sat.Span) (pos : event.val < s.watches.spans.val.length)
    (slot : s.watches.spans.val[event.val] = sp)
    (covered : Held s sp.start.val (sp.start.val + sp.len.val)) :
    LongReady ops s event l := by
  refine ⟨sp,pos,slot,covered.1,?_⟩
  intro stop eq t a path active
  have init : Held s sp.start.val stop.val := by rw [eq]; exact covered
  obtain ⟨same,low,high,tail⟩ := scan_closed (a := ⟨sp.start,stop⟩) init path
  change t = s at same
  change a.end = stop at high
  change Held t a.start.val a.end.val at tail
  subst t
  obtain ⟨w,read,value⟩ := tail.2 a.start.val le_rfl active
  obtain ⟨inside,hit⟩ := List.getElem?_eq_some_iff.mp value
  refine ⟨⟨sp,pos,slot,low,by rw [high,eq],tail.1⟩,nz,w,read,inside,?_⟩
  intro bad
  rw [getElem!_pos s.values.val (addr w).val inside,hit] at bad
  exact (bad rfl).elim

-- A push must not overwrite any remaining slot of the source.
-- The new arena is appended on growth. With spare space, use the
-- actual insertion address and the physical disjointness condition.
theorem push_outside {T : Type} {a b : sat.WatchLists T} {id : Usize}
    {sp : sat.Span} {item : T} (p : Pushed a id sp item b) (i : Nat)
    (bound : i < a.data.val.length)
    (apart : sp.len ≠ sp.capacity → i ≠ sp.start.val + sp.len.val) :
    b.data.val[i]? = a.data.val[i]? := by
  obtain ⟨t,_,_,cases⟩ := p
  split at cases
  next =>
    rw [cases.2.2,List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_left bound]
  next spare =>
    rw [cases.2.2,List.getElem?_set_ne (Ne.symm (apart spare))]

def SpanInv (a : sat.WatchLists sat.Watch) (bucket : Usize)
    (p : sat.Watch → Prop) (lo hi : Nat) :=
  (∃ src : sat.Span, a.spans.val[bucket.val]? = some src ∧
    src.start.val ≤ lo ∧ hi = src.start.val + src.len.val ∧ hi ≤ a.data.val.length) ∧
  ∀ i, lo ≤ i → i < hi → ∃ w, a.data.val[i]? = some w ∧ p w

theorem relocate_tail (a : sat.WatchLists sat.Watch) (src pos dst : Usize)
    (s t : sat.Span) (p : sat.Watch → Prop)
    (srcOK : src.val < a.spans.val.length) (dstOK : dst.val < a.spans.val.length)
    (source : a.spans.val[src.val] = s) (target : a.spans.val[dst.val] = t)
    (diff : src ≠ dst) (lo : s.start.val ≤ pos.val)
    (hi : pos.val < s.start.val + s.len.val) (fits : s.start.val + s.len.val ≤ a.data.val.length)
    (space : CanPush t a.data.val.length)
    (apart : s.start.val + s.len.val ≤ t.start.val ∨ t.start.val + t.capacity.val ≤ s.start.val)
    (tail : ∀ i, pos.val < i → i < s.start.val + s.len.val →
      ∃ w, a.data.val[i]? = some w ∧ p w) :
    sat.WatchLists.relocate sat.Watch.Insts.CoreMarkerCopy a src pos dst ⦃ out =>
      SpanInv out src p pos.val (s.start.val + s.len.val - 1) ⦄ := by
  apply spec_mono (relocate_exact sat.Watch.Insts.CoreMarkerCopy a src pos dst s t
    srcOK dstOK source target diff lo hi fits space (by rfl))
  rintro out ⟨short,data,start,_,len,eq,pushed⟩
  have sz : data.val.length = a.data.val.length := by simp [eq]
  have larger : data.val.length ≤ out.data.val.length := by
    obtain ⟨_,_,_,info⟩ := pushed
    split at info
    · rw [info.2.2]
      simp
    · simp [info.2.2]
  have ne : dst.val ≠ src.val := fun h => diff (UScalar.eq_of_val_eq h.symm)
  constructor
  · refine ⟨short,?_,by rw [start]; exact lo,by rw [start]; omega,by omega⟩
    obtain ⟨newSpan,updates,_⟩ := pushed
    rw [updates,List.getElem?_set_ne ne]
    simp only [Vec.set_val_eq,List.getElem?_set_self srcOK]
  intro i lower upper
  have old : out.data.val[i]? = data.val[i]? := by
    apply push_outside pushed
    · change i < data.val.length
      omega
    intro spare
    have sl := space.1
    have lt : t.len.val < t.capacity.val := by
      have neq : t.len.val ≠ t.capacity.val := fun h => spare (UScalar.eq_of_val_eq h)
      omega
    omega
  rw [old,eq]
  by_cases current : pos.val = i
  · subst i
    rw [List.getElem?_set_self (by omega)]
    obtain ⟨w,hit,good⟩ := tail (s.start.val + s.len.val - 1) (by omega) (by omega)
    rw [getElem?_pos a.data.val _ (by omega)] at hit
    exact ⟨w,hit,good⟩
  · rw [List.getElem?_set_ne current]
    exact tail i (by omega) (by omega)

-- Nonempty buckets with a live blocker in each slot do not mutate
-- the heap. The cursor, not the list of unassigned variables, decreases
-- the measure for this loop.
theorem held_drain {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (event : Usize) (l : I32) (sp : sat.Span)
    (pos : event.val < s.watches.spans.val.length)
    (slot : s.watches.spans.val[event.val] = sp)
    (covered : Held s sp.start.val (sp.start.val + sp.len.val)) :
    sat.Search.propagate_watches ops s event l ⦃ out => out = (none,s) ⦄ := by
  have fit := covered.1
  simp only [sat.Search.propagate_watches,sat.WatchLists.span,Vec.index_slice_index,
    lift,bind_ok,Std.bind_assoc]
  apply spec_bind (Vec.index_usize_spec s.watches.spans event pos)
  intro z hz
  rw [slot] at hz
  subst z
  apply spec_bind (UScalar.add_spec (x := sp.start) (y := UScalar.cast .Usize sp.len)
    (by scalar_tac))
  intro stop eq
  rw [U32.cast_Usize_val_eq] at eq
  unfold sat.Search.propagate_watches_loop
  apply loop.spec_decr_nat (fun p => p.2.end.val - p.2.start.val)
    (fun p => p.1 = s ∧ Held s p.2.start.val p.2.end.val)
  · rintro ⟨t,a⟩ ⟨same,h⟩
    change t = s at same
    change Held s a.start.val a.end.val at h
    subst t
    apply spec_mono (exposes _ _ (held_step ops s event l a h))
    rintro out ⟨moved,edge⟩
    cases out with
    | done result => exact moved.1
    | cont pair =>
      obtain ⟨u,b⟩ := pair
      change u = s ∧ b.start.val = a.start.val + 1 ∧ b.end = a.end at moved
      have live : a.start.val < a.end.val := by
        by_contra no
        have stop : ¬ a.start < a.end := no
        simp only [sat.Search.propagate_watches_loop.body,ite_eq_right stop] at edge
        cases Result.ok_injective edge
      obtain ⟨us,inc,last⟩ := moved
      exact ⟨⟨us,held_suffix (a := a) (b := b) h (by omega) last⟩,
        show b.end.val - b.start.val < a.end.val - a.start.val by rw [last,inc]; omega⟩
  · refine ⟨rfl,?_⟩
    change Held s sp.start.val stop.val
    rw [eq]
    exact covered

-- Only the current fired queue entry is needed. Require that the
-- initial blockers actually occur in the log, so Grows suffices.
def Logged {A : Type} (s : sat.Search A) (event : Usize) :=
  ∃ sp : sat.Span, s.watches.spans.val[event.val]? = some sp ∧
    Held s sp.start.val (sp.start.val + sp.len.val) ∧
    ∀ i, sp.start.val ≤ i → i < sp.start.val + sp.len.val →
      ∀ w : sat.Watch, s.watches.data.val[i]? = some w → addr w ∈ s.log.val

theorem held_grows {A : Type} {s t : sat.Search A} {event : Usize}
    (start : Logged s event) (same : t.watches = s.watches) (growth : Grows s t) :
    Logged t event := by
  obtain ⟨sp,read,⟨fit,held⟩,active⟩ := start
  refine ⟨sp,by rw [same,read],⟨by rw [same]; exact fit,?_⟩,?_⟩
  · intro i lo hi
    obtain ⟨w,ptr,lit⟩ := held i lo hi
    exact ⟨w,by rw [same,ptr],(growth.2.2 _ (active i lo hi w ptr)).trans lit⟩
  · intro i lo hi w ptr
    rw [same] at ptr
    exact growth.1.subset (active i lo hi w ptr)

theorem queue_held {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (pending : s.consumed.val < s.log.val.length) (store : Stored s)
    (blocks : ∀ (event : Usize) (l : I32),
      s.log.val[s.consumed.val]? = some (variableOf l) →
      s.values.val[(variableOf l).val]? = some l →
      event.val = WatchBucket.address l → Logged s event) :
    sat.Search.propagate_queue_loop.body ops s ⦃ Step s ⦄ := by
  apply advance_reachable run pending store
  intro next event lit t nextTr inc head address nz call _ same _ live
  obtain ⟨v,h⟩ := closure run
  have trail := h.2.1.1
  have mem := List.mem_of_getElem? head
  obtain ⟨_,read,_⟩ := trail.2.2 _ mem
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  have small : (magnitude lit).val < 2147483648 := by
    unfold variableOf index at inside
    rw [U32.cast_Usize_val_eq] at inside
    exact lt_of_lt_of_le inside store.1
  have pos : event.val < s.binary.spans.val.length := by
    have slots := store.2.1
    unfold variableOf index at inside
    rw [U32.cast_Usize_val_eq] at inside
    unfold WatchBucket.address WatchBucket.polarity at address
    split at address <;> omega
  let sp := s.binary.spans.val[event.val]
  obtain ⟨fits,space,rows,indices⟩ := store.2.2 lit event pos nz inside address
  let u := {s with consumed := next}
  have past : Steps ops base db u tr :=
    .consume run next (show s.consumed.val ≤ next.val by omega) (by omega)
  have room := span_safe past sp fits space indices
  have valid : Trail u := ⟨show next.val ≤ s.log.val.length by omega,trail.2⟩
  have result := binary_advance ops u event valid
    ⟨sp,pos,rfl,room,fun i lo hi w hit => (rows i lo hi w hit).1⟩
  change sat.Search.propagate_binary ops u event = ok (none,t) at call
  rw [call,spec_ok] at result
  have growth : Grows s t := result.2.1
  have original := (growth.2.2 _ mem).symm.trans live
  obtain ⟨span,atSlot,held,_⟩ := held_grows (blocks event lit head original address) same growth
  obtain ⟨ok,entry⟩ := List.getElem?_eq_some_iff.mp atSlot
  have sign : lit.val ≠ IScalar.min .I32 := by
    have lim := key_val lit
    unfold variableOf index at lim
    rw [U32.cast_Usize_val_eq] at lim
    have min : IScalar.min .I32 = -2147483648 := by scalar_tac
    rw [min]
    omega
  exact long_ready ops t event lit sign span ok entry held

-- Logical content of the destination, independent of arena placement.
def Appended {T : Type} (a b : sat.WatchLists T) (id : Usize) (s : sat.Span) (x : T) :=
  ∃ t : sat.Span, b.spans.val[id.val]? = some t ∧ t.len.val = s.len.val+1 ∧
    t.start.val + t.len.val ≤ b.data.val.length ∧
    b.data.val[t.start.val+s.len.val]? = some x ∧
    ∀ i, i < s.len.val → b.data.val[t.start.val+i]? = a.data.val[s.start.val+i]?

theorem push_content {T : Type} {a b : sat.WatchLists T} {id : Usize}
    {s : sat.Span} {x : T} (p : Pushed a id s x b)
    (inside : id.val < a.spans.val.length) (space : CanPush s a.data.val.length) :
    Appended a b id s x := by
  obtain ⟨t,update,size,form⟩ := p
  obtain ⟨cap,fit,_⟩ := space
  refine ⟨t,by rw [update,List.getElem?_set_self inside],size,?_⟩
  split at form
  next full =>
    obtain ⟨start,_,data⟩ := form
    have growBy : s.len.val < grow s := by
      unfold grow
      omega
    let xs := a.data.val.slice s.start.val (s.start.val+s.len.val)
    have len : xs.length = s.len.val := by
      simp only [xs,List.slice,List.length_take,List.length_drop]
      omega
    change b.data.val = a.data.val ++ xs ++ List.replicate (grow s - s.len.val) x at data
    rw [start,data]
    refine ⟨?_,?_,?_⟩
    · rw [List.length_append,List.length_append,List.length_replicate,len]
      omega
    · rw [List.getElem?_append_right (by rw [List.length_append,len])]
      simp [len,show s.len.val < grow s from growBy]
    · intro i bound
      rw [List.getElem?_append_left (by rw [List.length_append,len]; omega),
          List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
      unfold xs List.slice
      rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  next spare =>
    obtain ⟨start,_,data⟩ := form
    have neq : s.len.val ≠ s.capacity.val := fun eq => spare (UScalar.eq_of_val_eq eq)
    rw [start,data]
    exact ⟨by rw [List.length_set]; omega,List.getElem?_set_self (by omega),
      fun i lt => List.getElem?_set_ne (by omega)⟩

theorem relocate_both (a : sat.WatchLists sat.Watch) (src pos dst : Usize)
    (s t : sat.Span) (p : sat.Watch → Prop)
    (srcOK : src.val < a.spans.val.length) (dstOK : dst.val < a.spans.val.length)
    (source : a.spans.val[src.val] = s) (target : a.spans.val[dst.val] = t)
    (diff : src ≠ dst) (lo : s.start.val ≤ pos.val)
    (hi : pos.val < s.start.val + s.len.val) (fits : s.start.val + s.len.val ≤ a.data.val.length)
    (space : CanPush t a.data.val.length)
    (apart : s.start.val + s.len.val ≤ t.start.val ∨ t.start.val + t.capacity.val ≤ s.start.val)
    (tail : ∀ i, pos.val < i → i < s.start.val + s.len.val →
      ∃ w, a.data.val[i]? = some w ∧ p w) :
    sat.WatchLists.relocate sat.Watch.Insts.CoreMarkerCopy a src pos dst ⦃ out =>
      SpanInv out src p pos.val (s.start.val + s.len.val - 1) ∧
      Appended a out dst t (a.data.val[pos.val]'(by omega)) ⦄ := by
  apply spec_mono (spec_and
    (relocate_tail a src pos dst s t p srcOK dstOK source target diff lo hi fits space apart tail)
    (relocate_exact sat.Watch.Insts.CoreMarkerCopy a src pos dst s t
      srcOK dstOK source target diff lo hi fits space (by rfl)))
  rintro out ⟨kept,short,data,_,_,_,swap,pushed⟩
  have len : data.val.length = a.data.val.length := by simp [swap]
  obtain ⟨newSpan,read,size,limit,last,old⟩ := push_content pushed
    (by simpa [Vec.set_val_eq] using dstOK) (show CanPush t data.val.length by rw [len]; exact space)
  refine ⟨kept,newSpan,read,size,limit,last,?_⟩
  intro i idx
  have cap := space.1
  have ne : pos.val ≠ t.start.val+i := by omega
  have before := old i idx
  simpa only [swap,List.getElem?_set_ne ne] using before

theorem bucket_magnitude (l : I32) : (magnitude l).val = l.val.natAbs := by
  have h := key_val l
  unfold variableOf index at h
  rw [U32.cast_Usize_val_eq] at h
  exact h

theorem bucket_unique {a b : I32} (eq : WatchBucket.address a = WatchBucket.address b) :
    a = b := by
  unfold WatchBucket.address WatchBucket.polarity at eq
  rw [bucket_magnitude,bucket_magnitude] at eq
  apply IScalar.eq_of_val_eq
  by_cases na : a.val < 0 <;> by_cases nb : b.val < 0
  all_goals
    have sa : a < 0#i32 ↔ a.val < 0 := by rfl
    have sb : b < 0#i32 ↔ b.val < 0 := by rfl
    simp only [sa,sb,na,nb,ite_true,ite_false] at eq
    omega

-- For an arbitrary replacement, being nonfalse rules out the source
-- bucket. No special case for a particular word width or variable.
theorem distinct_target {A : Type} (s : sat.Search A) (l n d : I32)
    (live : s.values.val[(variableOf l).val]? = some l)
    (free : s.values.val[(variableOf n).val]!.val ≠ -n.val)
    (flip : d.val = -n.val) :
    WatchBucket.address l ≠ WatchBucket.address d := by
  intro same
  have eq := bucket_unique same
  subst d
  have pos : (variableOf l).val = (variableOf n).val := by
    rw [key_val,key_val,flip,Int.natAbs_neg]
  rw [pos] at live
  obtain ⟨ok,read⟩ := List.getElem?_eq_some_iff.mp live
  rw [getElem!_pos s.values.val _ ok,read] at free
  exact free flip

theorem slot_from_heap {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (event : Usize) (l : I32) (a : Interval) (w : sat.Watch)
    (live : s.values.val[(variableOf l).val]? = some l)
    (atEvent : event.val = WatchBucket.address l)
    (range : Room s event a)
    (entry : s.watches.data.val[a.start.val]? = some w)
    (blocker : (addr w).val < s.values.val.length)
    (count : s.values.val.length ≤ 2147483648)
    (spans : 2 * s.values.val.length ≤ s.watches.spans.val.length)
    (rows : s.values.val[(addr w).val]! ≠ w.other → RowSafe s (index w.id) l)
    (space : ∀ j (ok : j < s.watches.spans.val.length), j ≠ event.val →
      CanPush s.watches.spans.val[j] s.watches.data.val.length) :
    SlotSafe s event l a := by
  obtain ⟨_,h⟩ := closure run
  obtain ⟨trail,sv,sc,sl,_⟩ := h.2.1
  have size := trail_bound s trail
  have bound := (List.getElem?_eq_some_iff.mp live).choose
  rw [key_val] at bound
  have sign : l.val ≠ IScalar.min .I32 := by
    have min : IScalar.min .I32 = -2147483648 := by scalar_tac
    omega
  refine ⟨range,sign,w,entry,blocker,?_⟩
  intro miss
  have arch : s.watches.spans.val.length ≤ Usize.max := s.watches.spans.property
  refine ⟨rows miss,by omega,by omega,by omega,?_⟩
  intro n d valid free flip
  have small : (variableOf n).val < s.values.val.length := valid.1
  rw [key_val] at small
  have atD : (magnitude d).val = n.val.natAbs := by
    rw [bucket_magnitude,flip,Int.natAbs_neg]
  refine ⟨by omega,?_⟩
  intro dst address
  have diff : event.val ≠ dst.val := by
    rw [atEvent,address]
    exact distinct_target s l n d live free flip
  have inside : dst.val < s.watches.spans.val.length := by
    unfold WatchBucket.address WatchBucket.polarity at address
    split at address <;> omega
  exact ⟨fun eq => diff (congrArg UScalar.val eq),_,inside,rfl,
    space dst.val inside (Ne.symm diff)⟩

#print axioms held_step
#print axioms held_suffix
#print axioms scan_closed
#print axioms long_ready
#print axioms push_outside
#print axioms relocate_tail
#print axioms held_drain
#print axioms held_grows
#print axioms queue_held
#print axioms push_content
#print axioms relocate_both
#print axioms bucket_magnitude
#print axioms bucket_unique
#print axioms distinct_target
#print axioms slot_from_heap

end LongBucket
