import test_incremental

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat

namespace Rollback
open Chain Analysis SearchChain Reachable Incremental alloc.vec Propagation Translation

abbrev Entries := _root_.Array Entry
abbrev DB := _root_.Array Clause

def packed : (xs : List Usize) → Data.ListN.ListN Usize xs.length
  | [] => .nil
  | x :: xs => .cons x (packed xs)

theorem packed_val (xs : List Usize) : (packed xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (a :: ·) ih

def clip (v : Vec Usize) (n : Nat) : Vec Usize :=
  ⟨⟨(v.val.take n).length, packed (v.val.take n),
    le_trans (List.length_take_le' ..) v.property⟩⟩

theorem clip_val (v : Vec Usize) (n : Nat) : (clip v n).val = v.val.take n := packed_val _

-- A transient popped state has no valid consumption frontier yet. Do
-- not infer the new decision level until the whole suffix is removed.
def Core {A : Type} (s : sat.Search A) (base db : DB) (tr : List Entry) (v : Entries) :=
  representsSearch base db s tr v ∧ CompleteSlots s v

def peel {A : Type} (s : sat.Search A) (n : Nat) (x : Usize) : sat.Search A :=
  {s with log := clip s.log n, values := s.values.set x 0#i32, consumed := 0#usize}

theorem layer_step {base db : DB} {e : Entry} {tr : List Entry} {v : Entries}
    (run : Execution base db (e::tr) v) :
    layer tr ≤ e.level ∧ e.level ≤ layer tr+1 := by
  cases (all_prefixes run).2 with
  | save _ _ h =>
    by_cases decision : e.reason = 0 <;> simp [checkPush,decision] at h <;> omega

theorem last_physical {A : Type} {s : sat.Search A} {tr : List Entry} {e : Entry}
    (paired : mirror s (e::tr).reverse) :
    ∃ x : Usize, s.log.val = s.log.val.take tr.length ++ [x] ∧
      s.log.val[tr.length]! = x ∧ x.val = e.lit.natAbs ∧
      s.level.val[x.val]!.val = e.level ∧ x.val < s.values.val.length := by
  obtain ⟨len,read⟩ := paired
  simp only [List.reverse_cons,List.length_append,List.length_reverse,List.length_singleton] at len
  obtain ⟨x,l,d,c,slot,value,level,_,idx,_,eq⟩ := read tr.length e (by simp)
  obtain ⟨bound,actual⟩ := List.getElem?_eq_some_iff.mp slot
  obtain ⟨inside,atLevel⟩ := List.getElem?_eq_some_iff.mp level
  have tail := List.take_succ_eq_append_getElem bound
  rw [len,List.take_length,actual] at tail
  refine ⟨x,tail,by rw [getElem!_pos s.log.val _ bound,actual],?_,?_,
    (List.getElem?_eq_some_iff.mp value).choose⟩
  · rw [eq]; exact idx
  · rw [getElem!_pos s.level.val _ inside,atLevel,eq]

theorem peel_core {A : Type} {s : sat.Search A} {base db : DB} {tr : List Entry}
    {e : Entry} {v : Entries} (h : Core s base db (e :: tr) v)
    (x : Usize) (old : s.log.val = s.log.val.take tr.length ++ [x])
    (slot : x.val = e.lit.natAbs) (fits : x.val < s.values.val.length) :
    Core (peel s tr.length x) base db tr (v.set! e.lit.natAbs default) := by
  obtain ⟨⟨rows,⟨len,history⟩,run⟩,⟨⟨_,nodup,used⟩,size,cause,level,slots⟩⟩ := h
  let prior := s.log.val.take tr.length
  have taken : (peel s tr.length x).log.val = prior := clip_val ..
  have wrote : (peel s tr.length x).values.val = s.values.val.set x.val 0#i32 :=
    Vec.set_val_eq ..
  have parts : prior.Nodup ∧ ∀ y ∈ prior, x.val ≠ y.val := by
    rw [old,List.nodup_append] at nodup
    exact ⟨nodup.1,fun y hy eq => nodup.2.2 y hy x (by simp) (UScalar.eq_of_val_eq eq.symm)⟩
  have short : prior.length = tr.length := by
    simp only [List.length_reverse,List.length_cons] at len
    simp only [prior,List.length_take]
    omega
  have atOld (y : Usize) (hy : y ∈ prior) :
      (peel s tr.length x).values.val[y.val]? = s.values.val[y.val]? := by
    rw [wrote,List.getElem?_set_ne (parts.2 y hy)]
  have trimmed : mirror (peel s tr.length x) tr.reverse := by
    refine ⟨by rw [taken,short,List.length_reverse],?_⟩
    intro i a hit
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨y,l,d,c,loc,val,lev,src,addr,nz,eq⟩ := history i a
      (by rw [List.reverse_cons,List.getElem?_append_left lt,hit])
    rw [List.length_reverse] at lt
    have find : prior[i]? = some y := by
      rw [old,List.getElem?_append_left (show i < prior.length by omega)] at loc
      exact loc
    refine ⟨y,l,d,c,by rw [taken,find],?_,lev,src,addr,nz,eq⟩
    rwa [atOld y (List.mem_of_getElem? find)]
  have queue : Trail (peel s tr.length x) := by
    unfold Trail
    rw [taken]
    refine ⟨Nat.zero_le _,parts.1,?_⟩
    intro y hy
    rw [atOld y hy]
    exact used y (by rw [old]; exact List.mem_append_left _ hy)
  refine ⟨⟨rows,trimmed,.pop run⟩,⟨queue,?_,?_,?_,?_⟩⟩
  · simp [wrote,size]
  · simpa [peel] using cause
  · simpa [peel] using level
  intro i l read
  rw [wrote] at read
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,← slot,taken]
  by_cases eq : x.val = i
  · subst i
    rw [List.getElem?_set_self fits] at read
    cases read
    exact ⟨⟨default,by simp [show x.val < v.size by omega],rfl⟩,fun ne => (ne rfl).elim⟩
  · rw [List.getElem?_set_ne eq] at read
    obtain ⟨correspond,live⟩ := slots i l read
    rw [ite_eq_right eq]
    refine ⟨correspond,?_⟩
    intro nz
    have mem := live nz
    rw [old,List.map_append,List.mem_append] at mem
    exact mem.resolve_right (by simp [Ne.symm eq])

theorem undo_le (levels log : List Usize) (target : Usize) (vs : List I32) (n : Nat) :
    (SearchChain.undo levels log target vs n).2 ≤ n := by
  induction n generalizing vs with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [SearchChain.undo]
    split
    · exact le_rfl
    · exact Nat.le.step (ih _)

theorem finish_core {A : Type} {base db : DB}
    (s t : sat.Search A) (tr : List Entry) (v : Entries) (h : Core s base db tr v)
    (rows : t.db = s.db) (cs : t.cause = s.cause) (ls : t.level = s.level)
    (depth : t.depth.val = layer tr) (log : t.log.val = s.log.val.take t.consumed.val)
    (actual : (t.values.val,t.consumed.val) = (s.values.val,s.log.val.length)) :
    ∃ w, Stable t base db tr w ∧ t.consumed.val = t.log.val.length := by
  obtain ⟨same,endAt⟩ := Prod.mk.inj actual
  rw [endAt,List.take_length] at log
  refine ⟨v,⟨?_,?_,depth⟩,by rw [log,endAt]⟩
  · simpa only [representsSearch,mirror,atRank,rows,cs,ls,log,same] using h.1
  · unfold CompleteSlots Trail
    rw [same,cs,ls,log,endAt]
    exact ⟨⟨le_rfl,h.2.1.2⟩,h.2.2⟩

theorem undo_take (levels log : List Usize) (target : Usize) (vs : List I32)
    (k n : Nat) (le : n ≤ k) (fit : k ≤ log.length) :
    SearchChain.undo levels (log.take k) target vs n =
      SearchChain.undo levels log target vs n := by
  induction n generalizing vs with
  | zero => rfl
  | succ n ih =>
    have inside : n < (log.take k).length := by rw [List.length_take]; omega
    have eq : (log.take k)[n]! = log[n]! := by
      rw [getElem!_pos (log.take k) _ inside,List.getElem_take,getElem!_pos log n (by omega)]
    simp only [SearchChain.undo,eq]
    split
    · rfl
    · exact ih _ (by omega)

def shortened (target : Nat) : List Entry → List Entry
  | [] => []
  | e :: tr => if e.level ≤ target then e :: tr else shortened target tr

-- Characterize the exact live suffix by the mathematical rollback,
-- leaving stale metadata at unwritten slots untouched.
theorem recover {A : Type} {base db : DB} (s : sat.Search A)
    (tr : List Entry) (v : Entries) (h : Core s base db tr v)
    (target : Usize) (le : target.val ≤ layer tr)
    (t : sat.Search A)
    (rows : t.db = s.db) (cs : t.cause = s.cause) (ls : t.level = s.level)
    (depth : t.depth = target)
    (log : t.log.val = s.log.val.take t.consumed.val)
    (actual : (t.values.val,t.consumed.val) =
      SearchChain.undo s.level.val s.log.val target s.values.val s.log.val.length) :
    ∃ w, Stable t base db (shortened target.val tr) w ∧ t.consumed.val = t.log.val.length := by
  induction tr generalizing s v
  all_goals
    have len := h.1.2.1.1
    rw [List.length_reverse] at len
  case cons e tr ih =>
    obtain ⟨x,old,last,slot,level,fit⟩ := last_physical h.1.2.1
    rw [List.length_cons] at len
    rw [← len, SearchChain.undo,last] at actual
    by_cases over : target.val < e.level
    · have no : ¬s.level.val[x.val]! ≤ target := by
        intro contra
        exact Nat.not_le_of_lt over (level ▸ (show s.level.val[x.val]!.val ≤ target.val from contra))
      rw [ite_eq_right no] at actual
      have less := layer_step h.1.2.2
      have next := peel_core h x old slot fit
      have bound : tr.length < s.log.val.length := by omega
      have sz : (peel s tr.length x).log.val.length = tr.length := by
        rw [show (peel s tr.length x).log.val = s.log.val.take tr.length from clip_val ..,
            List.length_take]
        omega
      have cleared : (peel s tr.length x).values.val = s.values.val.set x.val 0#i32 :=
        Vec.set_val_eq ..
      have endLe : t.consumed.val ≤ tr.length := by
        exact le_trans (congrArg Prod.snd actual).le (undo_le ..)
      rw [shortened,ite_eq_right (Nat.not_le_of_lt over)]
      apply ih _ _ next (by omega) rows cs ls
      · rw [show (peel s tr.length x).log.val = s.log.val.take tr.length from clip_val ..,
          List.take_take,min_eq_left endLe]
        exact log
      · rw [sz,cleared,show (peel s tr.length x).log.val = s.log.val.take tr.length from clip_val ..,
          undo_take _ _ _ _ _ _ le_rfl bound.le]
        exact actual
    have yes : s.level.val[x.val]! ≤ target := show s.level.val[x.val]!.val ≤ target.val by
      rw [level]; omega
    rw [ite_eq_left yes,len] at actual
    rw [shortened,ite_eq_left (Nat.le_of_not_gt over)]
    exact finish_core s t _ _ h rows cs ls (by rw [depth]; exact Nat.le_antisymm le (by exact Nat.le_of_not_gt over))
      log actual
  case nil =>
    rw [← len,List.length_nil,SearchChain.undo] at actual
    rw [List.length_nil] at len
    rw [len] at actual
    exact finish_core s t _ _ h rows cs ls (by rw [depth]; exact Nat.le_antisymm le (Nat.zero_le _))
      log actual

-- The wrapper applies Vec::truncate to the log exactly once after
-- rollback returns its new cursor. clip is the list meaning of truncate.
def commit {A : Type} (p : Usize × sat.Search A) : sat.Search A :=
  {p.2 with log := clip p.2.log p.1.val}

theorem rollback_stable {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (base db : DB) (tr : List Entry) (v : Entries) (h : Stable s base db tr v)
    (target : Usize) (le : target ≤ s.depth) :
    sat.Search.rollback ops s target ⦃ out =>
      ∃ w, Stable (commit out) base db (shortened target.val tr) w ∧
        (commit out).consumed.val = (commit out).log.val.length ⦄ := by
  apply spec_mono (rollback_ready ops s h.2.1 target)
  rintro ⟨stop,t⟩ ⟨eq,done⟩
  have below : target.val ≤ layer tr := by rw [← h.2.2]; exact le
  apply recover s tr v ⟨h.1,h.2.1⟩ target below (commit (stop,t))
  all_goals
    dsimp only at eq done
    unfold commit
    dsimp only
    rw [eq]
  all_goals first | exact done | exact clip_val ..

theorem shortened_exact {base db : DB} {tr : List Entry} {v : Entries}
    (h : Execution base db tr v) (target : Nat) :
    shortened target tr = tr.filter (fun e => decide (e.level ≤ target)) ∧
      ∀ e ∈ tr, e.level ≤ layer tr := by
  induction tr generalizing v with
  | nil => simp [shortened]
  | cons a rest ih =>
    obtain ⟨low,_⟩ := layer_step h
    obtain ⟨tail,bound⟩ := ih (.pop h)
    refine ⟨?_,?_⟩
    · rw [shortened,List.filter_cons]
      by_cases keep : a.level ≤ target
      · have all : rest.filter (fun e => decide (e.level ≤ target)) = rest :=
          List.filter_eq_self.mpr (fun e mem => decide_eq_true (le_trans (bound e mem) (le_trans low keep)))
        simp [keep,all]
      · simp [keep,tail]
    · intro e mem
      rcases List.mem_cons.mp mem with rfl|inRest
      · exact le_rfl
      · exact le_trans (bound e inRest) low

-- Prove closure over a sequence, rather than assuming a finished state
-- for each intermediate push and pop. Learning can also change the DB.
inductive Steps {A : Type} (ops : sat.Activity A) (base : DB) :
    DB → sat.Search A → List Entry → Prop where
  | init {s : sat.Search A} (n : Nat) (rows : aligned s.db base)
      (vs : s.values.val = List.replicate n 0#i32)
      (cs : s.cause.val.length = n) (ls : s.level.val.length = n)
      (log : s.log.val = []) (zero : s.depth.val = 0) (start : s.consumed.val = 0) :
      Steps ops base base s []
  | force {s t db tr l id} (prior : Steps ops base db s tr)
      (nz : l ≠ 0#i32) (free : s.values.val[(variableOf l).val]? = some 0#i32)
      (unit : unitAt s id l) (actual : sat.Search.record ops s l (some id) = ok t) :
      Steps ops base db t (⟨l.val,s.depth.val,id.val+1,tr.length⟩ :: tr)
  | decideVar {s t db tr l} (prior : Steps ops base db s tr)
      (nz : l ≠ 0#i32) (free : s.values.val[(variableOf l).val]? = some 0#i32)
      (drained : s.consumed.val = s.log.val.length) (actual : choose ops s l = ok t) :
      Steps ops base db t (⟨l.val,layer tr+1,0,tr.length⟩ :: tr)
  | rewind {s db tr out} (prior : Steps ops base db s tr)
      (target : Usize) (le : target ≤ s.depth)
      (actual : sat.Search.rollback ops s target = ok out) :
      Steps ops base db (commit out) (shortened target.val tr)
  | consume {s db tr} (prior : Steps ops base db s tr) (n : Usize)
      (lo : s.consumed ≤ n) (hi : n.val ≤ s.log.val.length) :
      Steps ops base db {s with consumed := n} tr
  | learn {s db tr top c idx links p prune row} (prior : Steps ops base db s tr)
      (newRows : sat.Rows I32) (layout : aligned newRows (db.push row))
      (proof : accept db top c idx links p prune row = true) :
      Steps ops base (db.push row) {s with db := newRows} tr

theorem closure {A : Type} {ops : sat.Activity A} {base db : DB}
    {s : sat.Search A} {tr : List Entry} (run : Steps ops base db s tr) :
    ∃ v, Stable s base db tr v := by
  induction run with
  | init n rows vs cs ls log zero start =>
    exact ⟨_,empty_stable _ _ rows n vs cs ls log zero start⟩
  | force _ nz free unit actual ih =>
    obtain ⟨v,h⟩ := ih
    have add := force_preserves ops _ _ _ _ _ h _ _ nz free unit
    rw [actual,spec_ok] at add
    exact ⟨_,add⟩
  | decideVar _ nz free drained actual ih =>
    obtain ⟨v,h⟩ := ih
    have add := decision_preserves ops _ _ _ _ _ h _ nz free drained
    rw [actual,spec_ok] at add
    exact ⟨_,add.1⟩
  | rewind _ target le actual ih =>
    obtain ⟨v,h⟩ := ih
    have back := rollback_stable ops _ _ _ _ _ h target le
    rw [actual,spec_ok] at back
    obtain ⟨w,stable,_⟩ := back
    exact ⟨w,stable⟩
  | consume _ _ _ hi ih =>
    obtain ⟨v,h⟩ := ih
    exact ⟨v,h.1,⟨⟨hi,h.2.1.1.2⟩,h.2.1.2⟩,h.2.2⟩
  | learn _ _ layout proof ih =>
    obtain ⟨v,h⟩ := ih
    exact ⟨v,⟨layout,h.1.2.1,.publish h.1.2.2 proof⟩,h.2⟩

#print axioms packed_val
#print axioms clip_val
#print axioms layer_step
#print axioms last_physical
#print axioms peel_core
#print axioms undo_le
#print axioms finish_core
#print axioms undo_take
#print axioms recover
#print axioms rollback_stable
#print axioms shortened_exact
#print axioms closure

end Rollback
