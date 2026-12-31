import test_closure

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace BinarySession
open CDCLSource SearchChain Propagation Translation Reachable Chain Analysis Incremental Rollback alloc.vec

-- A binary bucket for a fired literal must point to the actual
-- two-literal reason. Neither operand order is privileged.
def Reasons {A : Type} (s : sat.Search A) (lo hi : Nat) (lit : I32) :=
  ∀ i, lo ≤ i → i < hi → ∀ w : sat.Watch, s.binary.data.val[i]? = some w →
    w.other ≠ 0#i32 ∧ ∃ f : I32, f.val = -lit.val ∧
      (rowAt s.db (index w.id) [w.other,f] ∨ rowAt s.db (index w.id) [f,w.other])

theorem reason_unit {A : Type} {s : sat.Search A} {lit f l : I32} {id : Usize}
    (nz : lit ≠ 0#i32) (live : s.values.val[(variableOf lit).val]? = some lit)
    (opp : f.val = -lit.val)
    (rows : rowAt s.db id [l,f] ∨ rowAt s.db id [f,l]) :
    unitAt s id l := by
  have signed : lit.val ≠ 0 := fun h => nz (IScalar.eq_of_val_eq h)
  have n : f ≠ 0#i32 := by
    intro eq
    subst f
    change (0 : Int) = -lit.val at opp
    omega
  have same : (variableOf f).val = (variableOf lit).val := by
    rw [key_val,key_val,opp,Int.natAbs_neg]
  have off : ∃ v : I32, s.values.val[(variableOf f).val]? = some v ∧ v.val = -f.val :=
    ⟨lit,by rw [same,live],by omega⟩
  rcases rows with left | right
  · refine ⟨_,left,by simp,?_⟩
    intro x mem ne
    have : x = f := by simpa [ne] using mem
    exact this.symm ▸ And.intro n off
  · refine ⟨_,right,by simp,?_⟩
    intro x mem ne
    have : x = f := by simpa [ne] using mem
    exact this.symm ▸ And.intro n off

-- Reconstruct the actual record call from the in-place updates of
-- propagate_binary. No call-success assumption on the successor.
theorem forced_step {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (w : sat.Watch) (nz : w.other ≠ 0#i32)
    (free : s.values.val[(addr w).val]? = some 0#i32)
    (unit : unitAt s (index w.id) w.other)
    (log : Vec Usize) (append : log.val = s.log.val ++ [addr w]) :
    Steps ops base db {s with
        values := s.values.set (addr w) w.other
        cause := s.cause.set (addr w) (some (index w.id))
        level := s.level.set (addr w) s.depth
        log := log}
      (⟨w.other.val,s.depth.val,(index w.id).val+1,tr.length⟩ :: tr) := by
  obtain ⟨v,h⟩ := closure run
  obtain ⟨inside,unused⟩ := List.getElem?_eq_some_iff.mp free
  have room := free_room s h.2.1.1 _ free
  obtain ⟨_,sv,sc,sl,_⟩ := h.2.1
  have ca : (addr w).val < s.cause.val.length := by omega
  have le : (addr w).val < s.level.val.length := by omega
  have call := record_exact ops s w.other (some (index w.id)) inside unused ca le room
  obtain ⟨out,⟨⟨actual,eq,rfl⟩,exec⟩⟩ := spec_exists (exposes _ _ call)
  have agree : actual = log := by
    apply Vec.ext
    exact eq.trans append.symm
  subst actual
  exact .force run nz free unit exec

theorem visit_closed {A : Type} {ops : sat.Activity A} {base db : DB}
    {s t : sat.Search A} {tr : List Entry} {lo hi : Nat} {lit : I32}
    (run : Steps ops base db s tr) (nz : lit ≠ 0#i32)
    (live : s.values.val[(variableOf lit).val]? = some lit)
    (vis : Visited s lo hi t) (bucket : Reasons s lo hi lit) :
    lo ≤ hi ∧ t.db = s.db ∧ ∃ next, Steps ops base db t next := by
  obtain ⟨v,h⟩ := closure run
  have mem := (h.2.1.2.2.2.2 _ _ live).2 nz
  obtain ⟨x,member,atX⟩ := List.mem_map.mp mem
  induction vis with
  | initial => exact ⟨le_rfl,rfl,tr,run⟩
  | @held i u w _ _ _ _ ih =>
    obtain ⟨le,rest⟩ := ih (fun j l b => bucket j l (by omega))
    exact ⟨by omega,rest⟩
  | @forced i u w prior slot free log append ih =>
    obtain ⟨le,dbEq,tr',past⟩ := ih (fun j l b => bucket j l (by omega))
    obtain ⟨valid,f,opp,reason⟩ := bucket i le (by omega) w slot
    have growth := (visited_valid h.2.1.1 prior
      (fun j l b a r => (bucket j l (by omega) a r).1)).2.2.1
    have stays := growth.2.2 x member
    rw [atX,live] at stays
    rw [← dbEq] at reason
    have unit := reason_unit nz stays opp reason
    exact ⟨by omega,dbEq,_,forced_step past w valid free unit log append⟩

-- A nonzero variable slot is backed by the actual logged literal.
theorem occupied_abs {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (i : Nat) (v : I32) (hit : s.values.val[i]? = some v) (nz : v ≠ 0#i32) :
    v.val.natAbs = i := by
  obtain ⟨_,h⟩ := closure run
  obtain ⟨x,mem,idx⟩ := List.mem_map.mp ((h.2.1.2.2.2.2 i v hit).2 nz)
  obtain ⟨rank,read⟩ := List.getElem?_of_mem mem
  have bound := (List.getElem?_eq_some_iff.mp read).choose
  have length := h.1.2.1.1
  have ok : rank < tr.reverse.length := by omega
  obtain ⟨y,l,_,_,atRank,atVal,_,_,pos,_,_⟩ :=
    h.1.2.1.2 rank _ (getElem?_pos tr.reverse rank ok)
  have same := Option.some.inj (atRank.symm.trans read)
  rw [same,idx] at pos atVal
  rw [Option.some.inj (atVal.symm.trans hit)] at pos
  exact pos.symm

def FalseRow {A : Type} (s : sat.Search A) (db : DB) (id : Usize) :=
  ∃ row : Clause, db[id.val]? = some row ∧ row.length = 2 ∧
    ∀ l ∈ row, ∃ v : I32, s.values.val[l.natAbs]? = some v ∧ v.val = -l

theorem binary_conflict {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    {lit f l v : I32} {id : Usize}
    (live : s.values.val[(variableOf lit).val]? = some lit)
    (opp : f.val = -lit.val)
    (rows : rowAt s.db id [l,f] ∨ rowAt s.db id [f,l])
    (hit : s.values.val[(variableOf l).val]? = some v) (nz : v ≠ 0#i32)
    (ne : v ≠ l) : FalseRow s db id := by
  have abs := occupied_abs run _ v hit nz
  rw [key_val] at hit abs live
  have neq : v.val ≠ l.val := fun eq => ne (IScalar.eq_of_val_eq eq)
  have neg : v.val = -l.val := by omega
  obtain ⟨_,h⟩ := closure run
  obtain ⟨len,table⟩ := h.1.1
  have existsRow : ∃ ls, rowAt s.db id ls ∧ ls.Perm [l,f] := by
    rcases rows with a|b
    · exact ⟨_,a,.refl _⟩
    · exact ⟨_,b,.swap _ _ _⟩
  obtain ⟨ls,source,perm⟩ := existsRow
  have inside : id.val < db.size := by
    obtain ⟨_,_,_,read,_,_,_⟩ := source
    have lim := (List.getElem?_eq_some_iff.mp read).choose
    omega
  have row := getElem?_pos db id.val inside
  obtain ⟨xs,same,order⟩ := table id _ row
  rw [unique_row same source] at order
  have both := order.symm.trans (perm.map IScalar.val)
  refine ⟨_,row,both.length_eq,?_⟩
  intro b mem
  have m := both.mem_iff.mp mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨v,hit,neg⟩
  · exact ⟨lit,by rw [opp,Int.natAbs_neg,live],by omega⟩

theorem propagate_closed {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} {lit : I32} (run : Steps ops base db s tr)
    (nz : lit ≠ 0#i32) (live : s.values.val[(variableOf lit).val]? = some lit)
    (event : Usize) (sp : sat.Span) (pos : event.val < s.binary.spans.val.length)
    (slot : s.binary.spans.val[event.val] = sp)
    (room : InBounds s sp.start.val (sp.start.val + sp.len.val))
    (bucket : Reasons s sp.start.val (sp.start.val + sp.len.val) lit) :
    sat.Search.propagate_binary ops s event ⦃ out =>
      Advances s out.2 ∧ (out.2.db = s.db ∧ ∃ next, Steps ops base db out.2 next) ∧
      ∀ id, out.1 = some id → FalseRow out.2 db id ⦄ := by
  obtain ⟨v,h⟩ := closure run
  apply spec_mono (binary_exact ops s event sp pos slot room)
  rintro ⟨o,t⟩ done
  have advance := complete_valid h.2.1.1 done
    (fun i l b a r => (bucket i l b a r).1)
  refine ⟨advance,?_⟩
  cases o with
  | none => exact ⟨(visit_closed run nz live done bucket).2,by simp⟩
  | some id =>
    obtain ⟨i,b,vis,w,ptr,rfl,val,hit,nonzero,ne⟩ := done
    obtain ⟨lo,eq,next,past⟩ := visit_closed run nz live vis (fun j l u => bucket j l (by omega))
    refine ⟨⟨eq,next,past⟩,?_⟩
    intro id hid
    cases hid
    obtain ⟨_,f,opp,rows⟩ := bucket i lo b w ptr
    rw [← eq] at rows
    obtain ⟨x,mem,idx⟩ := List.mem_map.mp ((h.2.1.2.2.2.2 _ _ live).2 nz)
    have keep := advance.2.1.2.2 x mem
    rw [idx,live] at keep
    exact binary_conflict past keep opp rows hit nonzero ne

-- A single bound on the number of slots handles *all* reachable
-- log lengths. Slot and reason arrays do not need separate bounds.
theorem dispatch {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (pending : s.consumed.val < s.log.val.length)
    (count : s.values.val.length ≤ 2147483648)
    (spans : 2 * s.values.val.length ≤ s.binary.spans.val.length) :
    ∃ x : Usize, ∃ lit : I32,
      s.log.val[s.consumed.val]? = some x ∧ x.val = (variableOf lit).val ∧
      lit ≠ 0#i32 ∧ s.values.val[(variableOf lit).val]? = some lit ∧
      sat.bucket lit ⦃ event => event.val = WatchBucket.address lit ∧
        event.val < s.binary.spans.val.length ⦄ := by
  obtain ⟨v,h⟩ := closure run
  have length := h.1.2.1.1
  have ok : s.consumed.val < tr.reverse.length := by omega
  obtain ⟨x,lit,d,cause,loc,read,_,_,pos,nz,_⟩ :=
    h.1.2.1.2 _ _ (getElem?_pos tr.reverse _ ok)
  have small := (List.getElem?_eq_some_iff.mp read).choose
  have key : x.val = (variableOf lit).val := by rw [key_val,pos]
  rw [key] at read
  refine ⟨x,lit,loc,key,nz,read,?_⟩
  unfold variableOf index at key
  rw [U32.cast_Usize_val_eq] at key
  apply spec_mono (WatchBucket.bucket_correct lit (by omega))
  intro event address
  refine ⟨address,?_⟩
  unfold WatchBucket.address WatchBucket.polarity at address
  split at address <;> omega

theorem span_safe {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (sp : sat.Span)
    (stored : sp.start.val + sp.len.val ≤ s.binary.data.val.length)
    (cap : s.values.val.length + sp.len.val ≤ Usize.max)
    (bounds : ∀ i, sp.start.val ≤ i → i < sp.start.val + sp.len.val →
      ∀ w : sat.Watch, s.binary.data.val[i]? = some w → (addr w).val < s.values.val.length) :
    InBounds s sp.start.val (sp.start.val + sp.len.val) := by
  obtain ⟨v,h⟩ := closure run
  obtain ⟨trail,sv,sc,sl,_⟩ := h.2.1
  have len := trail_bound s trail
  refine ⟨by omega,stored,by omega,?_⟩
  intro i lo hi w read
  have := bounds i lo hi w read
  exact ⟨this,by omega,by omega⟩

-- Physical storage facts checked independently of a propagation outcome.
def Stored {A : Type} (s : sat.Search A) :=
  s.values.val.length ≤ 2147483648 ∧
  2 * s.values.val.length ≤ s.binary.spans.val.length ∧
  ∀ (lit : I32) (event : Usize) (pos : event.val < s.binary.spans.val.length),
    lit ≠ 0#i32 → (variableOf lit).val < s.values.val.length →
    event.val = WatchBucket.address lit →
    let sp := s.binary.spans.val[event.val]
    sp.start.val + sp.len.val ≤ s.binary.data.val.length ∧
    s.values.val.length + sp.len.val ≤ Usize.max ∧
    Reasons s sp.start.val (sp.start.val + sp.len.val) lit ∧
    ∀ i, sp.start.val ≤ i → i < sp.start.val + sp.len.val →
      ∀ w : sat.Watch, s.binary.data.val[i]? = some w → (addr w).val < s.values.val.length

theorem unchanged_watches {A : Type} {s t : sat.Search A} {lo hi : Nat}
    (visited : Visited s lo hi t) : t.watches = s.watches := by
  induction visited with
  | initial => rfl
  | held _ _ _ _ ih => exact ih
  | forced _ _ _ _ _ ih => exact ih

-- Limit the remaining obligation to the actual queue head and the
-- successor of this call. Steps alone admits unrelated initial heaps.
def Followup {A : Type} (ops : sat.Activity A) (base db : DB) (s : sat.Search A) :=
  ∀ (cursor event : Usize) (lit : I32) t next,
    cursor.val = s.consumed.val + 1 →
    s.log.val[s.consumed.val]? = some (variableOf lit) →
    event.val = WatchBucket.address lit → lit ≠ 0#i32 →
    sat.Search.propagate_binary ops {s with consumed := cursor} event = ok (none,t) →
    Steps ops base db t next → t.watches = s.watches → t.db = s.db →
    t.values.val[(variableOf lit).val]? = some lit → LongReady ops t event lit

-- Construct the precondition of the generated queue body, including
-- the binary-to-long transition. The remaining obligation concerns
-- physical long watches at reachable states, not a successful call.
theorem ready_of_storage {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (stored : Stored s)
    (long : Followup ops base db s) :
    Ready ops s := by
  intro x l slot read
  have pending := (List.getElem?_eq_some_iff.mp slot).choose
  obtain ⟨y,lit,atLog,atVar,nz,live,safe⟩ := dispatch run pending stored.1 stored.2.1
  have same := Option.some.inj (slot.symm.trans atLog)
  subst x
  rw [atVar] at read
  have equal := Option.some.inj (read.symm.trans live)
  subst l
  have inside := (List.getElem?_eq_some_iff.mp live).choose
  have small : (magnitude lit).val < 2147483648 := by
    unfold variableOf index at inside
    rw [U32.cast_Usize_val_eq] at inside
    exact lt_of_lt_of_le inside stored.1
  refine ⟨small,?_⟩
  intro event next address step
  obtain ⟨ev,eq,bound⟩ := spec_exists safe
  have pos : event.val < s.binary.spans.val.length := by omega
  obtain ⟨fits,cap,rows,indices⟩ := stored.2.2 lit event pos nz inside address
  let sp := s.binary.spans.val[event.val]
  let u := {s with consumed := next}
  have past : Steps ops base db u tr :=
    .consume run next (show s.consumed.val ≤ next.val by omega) (by omega)
  have room := span_safe past sp fits cap indices
  refine ⟨⟨sp,pos,rfl,room,fun i lo hi w hit => (rows i lo hi w hit).1⟩,?_⟩
  intro t edge
  have done := propagate_closed past nz live event sp pos rfl room rows
  change sat.Search.propagate_binary ops u event = ok (none,t) at edge
  rw [edge,spec_ok] at done
  obtain ⟨advance,⟨sameDb,tail,reachable⟩,_⟩ := done
  have sameValue := advance.2.1.2.2 y (List.mem_of_getElem? atLog)
  change t.values.val[y.val]? = s.values.val[y.val]? at sameValue
  rw [atVar,live] at sameValue
  have visited := binary_exact ops u event sp pos rfl room
  rw [edge,spec_ok] at visited
  have eq : t.watches = u.watches := unchanged_watches
    (show Visited u sp.start.val (sp.start.val + sp.len.val) t from visited)
  have key : y = variableOf lit := UScalar.eq_of_val_eq atVar
  exact long next event lit t tail step (key ▸ atLog) address nz edge reachable eq sameDb sameValue

theorem advance_reachable {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (pending : s.consumed.val < s.log.val.length) (stored : Stored s)
    (long : Followup ops base db s) :
    sat.Search.propagate_queue_loop.body ops s ⦃ Step s ⦄ := by
  obtain ⟨_,h⟩ := closure run
  exact advance_queue ops s h.2.1.1 pending (ready_of_storage run stored long)

-- A zero-length span discharges the follow-up obligation without
-- assuming anything about an unrelated Search heap or a future step.
theorem empty_scan {A : Type} (ops : sat.Activity A) (event : Usize) (lit : I32)
    (s : sat.Search A) (a : Interval) (empty : a.start.val = a.end.val)
    {out : Window A} (run : LongScan ops event lit (s,a) out) :
    out = (s,a) := by
  induction run with
  | start => rfl
  | @step t b u c past edge ih =>
    cases ih
    have stop : ¬ a.start < a.end := by
      change ¬ a.start.val < a.end.val
      omega
    simp only [sat.Search.propagate_watches_loop.body,ite_eq_right stop] at edge
    cases Result.ok_injective edge

theorem empty_ready {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (event : Usize) (lit : I32) (pos : event.val < s.watches.spans.val.length)
    (empty : s.watches.spans.val[event.val].len.val = 0)
    (fits : s.watches.spans.val[event.val].start.val ≤ s.watches.data.val.length) :
    LongReady ops s event lit := by
  let span := s.watches.spans.val[event.val]
  refine ⟨span,pos,rfl,by simpa only [span,empty,Nat.add_zero] using fits,?_⟩
  intro stop eq t b run active
  have same : span.start.val = stop.val := by simp [span,empty] at eq ⊢; omega
  have atStart := empty_scan ops event lit s ⟨span.start,stop⟩ same run
  have pair : b = ⟨span.start,stop⟩ := (Prod.mk.inj atStart).2
  rw [pair] at active
  change span.start.val < stop.val at active
  omega

-- Concrete specialization: for heaps with allocated but empty long
-- buckets no LongReady assumption is required at any successor.
theorem only_binary {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr)
    (pending : s.consumed.val < s.log.val.length) (stored : Stored s)
    (spans : 2 * s.values.val.length ≤ s.watches.spans.val.length)
    (empty : ∀ i (h : i < s.watches.spans.val.length),
      s.watches.spans.val[i].len.val = 0 ∧
      s.watches.spans.val[i].start.val ≤ s.watches.data.val.length) :
    sat.Search.propagate_queue_loop.body ops s ⦃ Step s ⦄ := by
  apply advance_reachable run pending stored
  intro cursor event lit t next _ head address _ _ _ unchanged _ _
  obtain ⟨v,h⟩ := closure run
  have mem := List.mem_of_getElem? head
  obtain ⟨_,read,_⟩ := h.2.1.1.2.2 _ mem
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  unfold variableOf index at inside
  rw [U32.cast_Usize_val_eq] at inside
  have pos : event.val < s.watches.spans.val.length := by
    unfold WatchBucket.address WatchBucket.polarity at address
    split at address <;> omega
  have actual : event.val < t.watches.spans.val.length := by rw [unchanged]; exact pos
  apply empty_ready ops t event lit actual
  · simpa only [unchanged] using (empty event.val pos).1
  · simpa only [unchanged] using (empty event.val pos).2

def EmptyLong {A : Type} (s : sat.Search A) :=
  2 * s.values.val.length ≤ s.watches.spans.val.length ∧
  ∀ i (h : i < s.watches.spans.val.length),
    s.watches.spans.val[i].len.val = 0 ∧
    s.watches.spans.val[i].start.val ≤ s.watches.data.val.length

def Live {A : Type} (ops : sat.Activity A) (base db : DB) (s : sat.Search A) :=
  Stored s ∧ EmptyLong s ∧ ∃ tr, Steps ops base db s tr

theorem preserve_tables {A : Type} {s t : sat.Search A} {lo hi : Nat}
    (past : Visited s lo hi t) (store : Stored s) (empty : EmptyLong s) :
    Stored t ∧ EmptyLong t := by
  have same : t.binary = s.binary ∧ t.db = s.db ∧ t.values.val.length = s.values.val.length := by
    clear store empty
    induction past with
    | initial => exact ⟨rfl,rfl,rfl⟩
    | held _ _ _ _ ih => exact ih
    | forced _ _ _ _ _ ih =>
      exact ⟨ih.1,ih.2.1,by simp [Vec.set_val_eq,ih.2.2]⟩
  have watch := unchanged_watches past
  unfold Stored EmptyLong Reasons at *
  simpa only [same.1,same.2.1,same.2.2,watch] using And.intro store empty

theorem skip_empty {A : Type} (ops : sat.Activity A) (s : sat.Search A) (event : Usize)
    (lit : I32) (empty : EmptyLong s) (room : event.val < 2 * s.values.val.length) :
    sat.Search.propagate_watches ops s event lit ⦃ out => out = (none,s) ⦄ := by
  have inside := lt_of_lt_of_le room empty.1
  let sp := s.watches.spans.val[event.val]
  obtain ⟨zero,fit⟩ := empty.2 event.val inside
  change sp.len.val = 0 at zero
  change sp.start.val ≤ s.watches.data.val.length at fit
  simp only [sat.Search.propagate_watches,sat.WatchLists.span,Vec.index_slice_index,
    lift,bind_ok,Std.bind_assoc]
  apply spec_bind (Vec.index_usize_spec s.watches.spans event inside)
  intro z hz
  change z = sp at hz
  subst z
  apply spec_bind (UScalar.add_spec (x := sp.start) (y := UScalar.cast .Usize sp.len)
    (by scalar_tac))
  intro stop eq
  rw [U32.cast_Usize_val_eq,zero,Nat.add_zero] at eq
  have no : ¬ sp.start < stop := by rw [UScalar.eq_of_val_eq eq]; exact lt_irrefl _
  unfold sat.Search.propagate_watches_loop
  rw [loop.eq_1]
  simp only [sat.Search.propagate_watches_loop.body,ite_eq_right no,bind_ok,spec_ok]

def Effect {A : Type} (ops : sat.Activity A) (base db : DB) (s : sat.Search A) :
    ControlFlow (sat.Search A) (Option Usize × sat.Search A) → Prop
  | .cont t => Progressed s t ∧ Live ops base db t
  | .done (o,t) => Progressed s t ∧ Live ops base db t ∧ ∃ id, o = some id ∧ FalseRow t db id

theorem queue_iteration {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} (h : Live ops base db s)
    (pending : s.consumed.val < s.log.val.length) :
    sat.Search.propagate_queue_loop.body ops s ⦃ Effect ops base db s ⦄ := by
  obtain ⟨stored,empty,tr,run⟩ := h
  obtain ⟨x,l,slot,key,nz,live,safe⟩ := dispatch run pending stored.1 stored.2.1
  have lt : s.consumed < s.log.len := pending
  simp only [sat.Search.propagate_queue_loop.body,ite_eq_left lt,Vec.index_slice_index]
  apply spec_bind (Vec.index_usize_spec s.log s.consumed pending)
  intro y hy
  rw [getElem?_pos s.log.val s.consumed.val pending] at slot
  have matchX := hy.trans (Option.some.inj slot)
  rw [matchX,UScalar.eq_of_val_eq key]
  obtain ⟨valid,read⟩ := List.getElem?_eq_some_iff.mp live
  apply spec_bind (Vec.index_usize_spec s.values (variableOf l) valid)
  intro w hw
  subst w
  rw [read]
  apply spec_bind safe
  rintro event ⟨address,pos⟩
  apply spec_bind (UScalar.add_spec (x := s.consumed) (y := 1#usize) (by scalar_tac))
  intro next inc
  have step : next.val = s.consumed.val + 1 := by simpa using inc
  let u := {s with consumed := next}
  have past : Steps ops base db u tr :=
    .consume run next (show s.consumed.val ≤ next.val by omega) (by omega)
  let sp := s.binary.spans.val[event.val]
  obtain ⟨fits,cap,rows,indices⟩ := stored.2.2 l event pos nz valid address
  have room := span_safe past sp fits cap indices
  apply spec_bind (exposes _ _ (propagate_closed past nz live event sp pos rfl room rows))
  rintro ⟨o,t⟩ ⟨⟨first,⟨_,reachable⟩,conflict⟩,edge⟩
  change Advances u t at first
  have count : t.consumed = next := first.2.2
  have progress : Progressed s t := ⟨first.1,first.2.1,by rw [count,step]⟩
  have done := binary_exact ops u event sp pos rfl room
  rw [edge,spec_ok] at done
  have tables : Stored t ∧ EmptyLong t := by
    cases o with
    | none => exact preserve_tables (show Visited u _ _ t from done) stored empty
    | some id =>
      obtain ⟨i,_,vis,_⟩ := done
      exact preserve_tables vis stored empty
  have good : Live ops base db t := ⟨tables.1,tables.2,reachable⟩
  cases o with
  | some id => exact (spec_ok ..).mpr ⟨progress,good,id,rfl,conflict id rfl⟩
  | none =>
    have bound : event.val < 2 * t.values.val.length := by
      rw [← progress.2.1.2.1]
      unfold variableOf index at valid
      rw [U32.cast_Usize_val_eq] at valid
      unfold WatchBucket.address WatchBucket.polarity at address
      split at address <;> omega
    apply spec_bind (skip_empty ops t event l tables.2 bound)
    rintro _ rfl
    exact (spec_ok ..).mpr ⟨progress,good⟩

theorem binary_queue {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} (start : Live ops base db s) :
    sat.Search.propagate_queue ops s ⦃ out =>
      Live ops base db out.2 ∧ Grows s out.2 ∧
      (out.1 = none → out.2.consumed.val = out.2.log.val.length) ∧
      (∀ id, out.1 = some id → FalseRow out.2 db id) ⦄ := by
  unfold sat.Search.propagate_queue sat.Search.propagate_queue_loop
  apply loop.spec_decr_nat (fun t => s.values.val.length - t.consumed.val)
    (fun t => Live ops base db t ∧ Grows s t)
  · rintro t ⟨h,grow⟩
    obtain ⟨tr,past⟩ := h.2.2
    obtain ⟨v,stable⟩ := closure past
    have trail := stable.2.1.1
    by_cases work : t.consumed.val < t.log.val.length
    · have top := trail_bound t trail
      rw [← grow.2.1] at top
      apply spec_mono (queue_iteration h work)
      intro out step
      cases out with
      | cont u =>
        change Progressed t u ∧ Live ops base db u at step
        obtain ⟨⟨_,g,eq⟩,okU⟩ := step
        exact ⟨⟨okU,grows_trans grow g⟩,by omega⟩
      | done pair =>
        rcases pair with ⟨o,u⟩
        simp only [Effect] at step
        obtain ⟨adv,okU,id,rfl,bad⟩ := step
        exact ⟨okU,grows_trans grow adv.2.1,by simp,by simpa using bad⟩
    · have stop : ¬ t.consumed < t.log.len := work
      simp only [sat.Search.propagate_queue_loop.body,ite_eq_right stop,spec_ok]
      exact ⟨h,grow,fun _ => le_antisymm trail.1 (le_of_not_gt work),by simp⟩
  · exact ⟨start,grows_refl _⟩

#print axioms reason_unit
#print axioms forced_step
#print axioms visit_closed
#print axioms occupied_abs
#print axioms binary_conflict
#print axioms propagate_closed
#print axioms dispatch
#print axioms span_safe
#print axioms unchanged_watches
#print axioms ready_of_storage
#print axioms advance_reachable
#print axioms empty_scan
#print axioms empty_ready
#print axioms only_binary
#print axioms preserve_tables
#print axioms skip_empty
#print axioms queue_iteration
#print axioms binary_queue

end BinarySession
