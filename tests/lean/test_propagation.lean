import test_search_chain

open Aeneas Aeneas.Std Result ControlFlow
open Aeneas.Std.WP ForceCheck
open logicsat
namespace Propagation
open Translation

-- Every physical swap preserves the multiset of signed literals.
theorem swap_exact (row : Slice I32) (a b : Usize)
    (ha : a.val < row.length) (hb : b.val < row.length) :
    core.slice.Slice.swap row a b ⦃ out =>
      out.val = row.val.swap a.val b.val ∧
      out.val.Perm row.val ∧ out.length = row.length ∧
      out.val[a.val]! = row.val[b.val]! ∧ out.val[b.val]! = row.val[a.val]! ∧
      ∀ i, i ≠ a.val → i ≠ b.val → out.val[i]! = row.val[i]! ⦄ := by
  apply spec_mono (core.slice.Slice.swap_spec row a b ha hb)
  intro out h
  have eq : out.val = row.val.swap a.val b.val := by
    apply List.ext_getElem (by simpa using h.1)
    intro i left right
    rw [← getElem!_pos out.val _ left, List.getElem_swap]
    split
    next first =>
      obtain ⟨rfl,valid⟩ := first
      rw [h.2.1,getElem!_pos row.val _ valid]
    next no =>
      split
      next second =>
        obtain ⟨rfl,valid⟩ := second
        rw [h.2.2.1,getElem!_pos row.val _ valid]
      next other =>
        have neA : i ≠ a.val := fun e => no ⟨e,hb⟩
        have neB : i ≠ b.val := fun e => other ⟨e,ha⟩
        rw [h.2.2.2 i neA neB,getElem!_pos row.val _ (by simpa using right)]
  exact ⟨eq,eq.symm ▸ List.swap_perm ..,h⟩

def variableOf (l : I32) := index (magnitude l)
def ValidLiteral (v : Slice I32) (l : I32) :=
  (variableOf l).val < v.val.length ∧ l.val ≠ IScalar.min .I32 ∧ l ≠ 0#i32

def Orient (row : Slice I32) (f : I32) (r : Slice I32) :=
  r.val.Perm row.val ∧ r.val[1]! = f ∧
  r.val = if row.val[0]! = f then row.val.swap 0 1 else row.val

theorem orient_exact (row : Slice I32) (f : I32) (n : 2 ≤ row.val.length)
    (watched : row.val[0]! = f ∨ row.val[1]! = f) :
    (if row.val[0]! = f then core.slice.Slice.swap row 0#usize 1#usize else ok row)
      ⦃ Orient row f ⦄ := by
  split
  next eq =>
    apply spec_mono (swap_exact row _ _ (by scalar_tac) (by scalar_tac))
    intro out h
    refine ⟨h.2.1,?_,?_⟩
    · simpa [eq] using h.2.2.2.2.1
    · simpa [eq] using h.1
  next no =>
    rw [spec_ok]
    exact ⟨List.Perm.refl _,watched.resolve_left no, by rw [ite_eq_right no]⟩

def Exhausted (r v : Slice I32) := ∀ j, 2 ≤ j → j < r.val.length → falsified r v j

def Outcome (r v : Slice I32) (a : sat.WatchAction) (out : Slice I32) : Prop :=
  let keep := r.val[0]!
  let value := v.val[(variableOf keep).val]!
  match a with
  | .Satisfied => value = keep ∧ out = r
  | .Move w => value ≠ keep ∧ ∃ k : Usize,
      First 2 r.val.length (falsified r v) k ∧ k.val < r.val.length ∧
      out.val = r.val.swap 1 k.val ∧ w = r.val[k.val]! ∧ out.val[1]! = w
  | .Unit => value = 0#i32 ∧ Exhausted r v ∧ out = r
  | .Conflict => value ≠ 0#i32 ∧ value ≠ keep ∧ Exhausted r v ∧ out = r

theorem inspect_exact (row v : Slice I32) (f : I32)
    (n : 2 ≤ row.val.length) (watched : row.val[0]! = f ∨ row.val[1]! = f)
    (safe : ∀ l ∈ row.val, ValidLiteral v l) :
    sat.inspect_watch row v f ⦃ res =>
      res.2.val.Perm row.val ∧ ∃ r, Orient row f r ∧
        res.1.1 = r.val[0]! ∧ Outcome r v res.1.2 res.2 ⦄ := by
  unfold sat.inspect_watch
  apply spec_bind (Slice.index_usize_spec row (0#usize) (by scalar_tac))
  intro x hx
  have eq : x = row.val[0]! := by rw [getElem!_pos row.val 0 (by omega),hx]; simp
  rw [eq]
  apply spec_bind (orient_exact row f n watched)
  intro r hr
  have size : 2 ≤ r.val.length := by rw [hr.1.length_eq]; exact n
  have valid (i : Nat) (h : i < r.val.length) : ValidLiteral v r.val[i]! := by
    rw [getElem!_pos r.val i h]
    exact safe _ (hr.1.mem_iff.mp (List.getElem_mem h))
  apply spec_bind (Slice.index_usize_spec r (1#usize) (by scalar_tac))
  intro y hy
  have yf : y = f := by
    rw [← hr.2.1,getElem!_pos r.val 1 (by omega),hy]
    simp
  apply spec_bind (massert_spec _ yf)
  intro _ _
  apply spec_bind (Slice.index_usize_spec r (0#usize) (by scalar_tac))
  intro keep hk
  have headEq : keep = r.val[0]! := by rw [getElem!_pos r.val 0 (by omega),hk]; simp
  have bound := (valid 0 (by omega)).1
  rw [headEq]
  simp only [unsigned_abs_correct,lift,bind_ok]
  apply spec_bind (Slice.index_usize_spec v _ bound)
  intro val hval
  have read : v.val[(variableOf r.val[0]!).val]! = val := by
    rw [getElem!_pos v.val _ bound,hval]
  split
  next yes =>
    rw [spec_ok]
    exact ⟨hr.1,r,hr,rfl,read.trans yes,rfl⟩
  next no =>
    have notTrue := mt (fun h => read.symm.trans h) no
    apply spec_bind (sat_replacement r v size (fun j _ h =>
      ⟨(valid j h).1,(valid j h).2.1⟩))
    intro k first
    split
    next within =>
      have kValid : k.val < r.val.length := within
      apply spec_bind (swap_exact r (1#usize) k (by scalar_tac) kValid)
      intro out hs
      have one : (1#usize).val < out.val.length := by rw [hs.2.1.length_eq]; scalar_tac
      apply spec_bind (Slice.index_usize_spec out _ one)
      intro w hw
      have atOne : out.val[1]! = w := by rw [getElem!_pos out.val 1 one,hw]; simp
      rw [spec_ok]
      exact ⟨hs.2.1.trans hr.1,r,hr,rfl,notTrue,k,first,kValid,hs.1,
        atOne.symm.trans hs.2.2.2.1,atOne⟩
    next endRow =>
      have stop : k.val = r.val.length := by
        have bound := first.1.2.1
        have ge : r.val.length ≤ k.val := Nat.le_of_not_lt endRow
        omega
      have all : Exhausted r v := fun j lo hi => first.1.2.2 j lo (by omega)
      split
      next unit =>
        rw [spec_ok]
        exact ⟨hr.1,r,hr,rfl,read.trans unit,all,rfl⟩
      next conflict =>
        rw [spec_ok]
        exact ⟨hr.1,r,hr,rfl,mt (fun h => read.symm.trans h) conflict,notTrue,all,rfl⟩

-- A model agrees with every assigned slot, with no constraint on free slots.
def trueAt (model : Nat → Bool) (l : I32) :=
  model (variableOf l).val = decide (l.val > 0)

def extendsValues (v : Slice I32) (model : Nat → Bool) :=
  ∀ x, x < v.val.length → v.val[x]!.val ≠ 0 → model x = decide (v.val[x]!.val > 0)

def satisfies (model : Nat → Bool) (ls : List I32) :=
  ∃ l ∈ ls, trueAt model l

theorem false_excludes (model : Nat → Bool) (v : Slice I32)
    (ext : extendsValues v model) (l : I32) (valid : ValidLiteral v l)
    (off : v.val[(variableOf l).val]!.val = -l.val) : ¬trueAt model l := by
  have nonzero : l.val ≠ 0 := by
    intro eq
    exact valid.2.2 (IScalar.eq_of_val_eq (by simpa using eq))
  unfold trueAt
  rw [ext _ valid.1 (by omega),off]
  by_cases h : l.val > 0
  · simp [h]; omega
  · simp [h]; omega

theorem exhausted_meaning (row v : Slice I32) (f : I32)
    (n : 2 ≤ row.val.length) (watched : row.val[0]! = f ∨ row.val[1]! = f)
    (safe : ∀ l ∈ row.val, ValidLiteral v l)
    (trigger : v.val[(variableOf f).val]!.val = -f.val)
    (consistent : ∀ l ∈ row.val, let value := v.val[(variableOf l).val]!;
      value = 0#i32 ∨ value = l ∨ value.val = -l.val)
    (model : Nat → Bool) (ext : extendsValues v model) :
    sat.inspect_watch row v f ⦃ res =>
      (satisfies model row.val ↔ satisfies model res.2.val) ∧
      (res.1.2 = .Unit → (satisfies model row.val ↔ trueAt model res.1.1)) ∧
      (res.1.2 = .Conflict → ¬satisfies model row.val) ∧
      (res.1.2 = .Satisfied → satisfies model row.val) ⦄ := by
  apply spec_mono (inspect_exact row v f n watched safe)
  rintro ⟨⟨keep,action⟩,out⟩ h
  obtain ⟨perm,r,hr,keq,act⟩ := h
  change keep = r.val[0]! at keq
  change Outcome r v action out at act
  have size : 2 ≤ r.val.length := by rw [hr.1.length_eq]; exact n
  have mem (j : Nat) (hj : j < r.val.length) : r.val[j]! ∈ row.val := by
    rw [getElem!_pos r.val _ hj]
    exact hr.1.mem_iff.mp (List.getElem_mem hj)
  have firstMem : keep ∈ row.val := keq.symm ▸ mem 0 (by omega)
  have onlyHead (all : Exhausted r v) : satisfies model row.val ↔ trueAt model keep := by
    constructor
    · rintro ⟨l,hl,t⟩
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem (hr.1.mem_iff.mpr hl)
      have val : r.val[j]! = l := by rw [getElem!_pos r.val j hj,eq]
      by_cases zero : j = 0
      · subst j
        rw [keq,val]
        exact t
      apply False.elim
      apply false_excludes model v ext l (safe l hl) _ t
      by_cases one : j = 1
      · subst j
        rw [← val,hr.2.1]
        exact trigger
      · rw [← val]
        exact all j (by omega) hj
    · exact fun h => ⟨keep,firstMem,h⟩
  refine ⟨?_,?_,?_,?_⟩
  · change satisfies model row.val ↔ satisfies model out.val
    simp only [satisfies,perm.mem_iff]
  · intro unit
    change action = .Unit at unit
    subst action
    exact onlyHead act.2.1
  · intro conflict satRow
    change action = .Conflict at conflict
    subst action
    have val := act.1
    have ne := act.2.1
    change v.val[(variableOf r.val[0]!).val]! ≠ 0#i32 at val
    change v.val[(variableOf r.val[0]!).val]! ≠ r.val[0]! at ne
    rw [← keq] at val ne
    have off := ((consistent keep firstMem).resolve_left val).resolve_left ne
    exact false_excludes model v ext keep (safe keep firstMem) off
      ((onlyHead act.2.2.1).mp satRow)
  · intro done
    change action = .Satisfied at done
    subst action
    have vkeep := act.1
    change v.val[(variableOf r.val[0]!).val]! = r.val[0]! at vkeep
    rw [← keq] at vkeep
    have ok := safe keep firstMem
    refine ⟨keep,firstMem,?_⟩
    unfold trueAt
    rw [ext _ ok.1 _,vkeep]
    rw [vkeep]
    exact fun h => ok.2.2 (IScalar.eq_of_val_eq (by simpa using h))

def live (log : Slice Usize) (seen : Slice Bool) (base stop : Nat) :=
  (List.range stop).filter fun i => decide (base ≤ i) && seen.val[log.val[i]!.val]!

theorem live_iff (log : Slice Usize) (seen : Slice Bool) (base stop i : Nat) :
    i ∈ live log seen base stop ↔ base ≤ i ∧ i < stop ∧ marked log seen i := by
  simp only [live, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,marked]
  tauto

theorem pop_latest (log : Slice Usize) (seen : Slice Bool) (cursor count : Usize) (base : Nat)
    (fits : cursor.val ≤ log.val.length)
    (valid : ∀ i, i < cursor.val → log.val[i]!.val < seen.val.length)
    (tracks : count.val = (live log seen base cursor.val).length)
    (pos : 0 < count.val) :
    sat.pop_pivot log seen cursor count ⦃ out =>
      let next := out.1.1
      let pivot := out.1.2.1
      let left := out.1.2.2
      next.val ∈ live log seen base cursor.val ∧
      pivot = log.val[next.val]! ∧ out.2 = seen.set pivot false ∧
      left.val + 1 = count.val ∧
      (∀ j ∈ live log seen base cursor.val, j ≤ next.val) ∧
      (left.val = 0 ↔ live log seen base cursor.val = [next.val]) ⦄ := by
  have nonempty : live log seen base cursor.val ≠ [] := by
    intro nil
    rw [nil] at tracks
    simp [tracks] at pos
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨above,lt,flag⟩ := (live_iff ..).mp hi
  unfold sat.pop_pivot
  apply spec_bind (massert_spec _ (by scalar_tac))
  intro _ _
  apply spec_bind (pivot_latest log seen cursor fits valid ⟨i,lt,flag⟩)
  intro next hx
  obtain ⟨before,hit,latest⟩ := hx
  have lower : base ≤ next.val := by
    by_contra bad
    exact latest i (by omega) lt flag
  have inside := (live_iff log seen base cursor.val next.val).mpr ⟨lower,before,hit⟩
  have indexOK := Nat.lt_of_lt_of_le before fits
  apply spec_bind (Slice.index_usize_spec log next indexOK)
  intro pivot hp
  have eq : pivot = log.val[next.val]! := by rw [getElem!_pos log.val _ indexOK,hp]
  have safe := valid next.val before
  rw [← eq] at safe
  apply spec_bind (Slice.update_spec seen pivot false safe)
  intro updated hu
  apply spec_bind (UScalar.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
  intro left dec
  have decr : left.val + 1 = count.val := by scalar_tac
  rw [spec_ok]
  refine ⟨inside,eq,hu,decr,?_,?_⟩
  · intro j h
    obtain ⟨_,bound,m⟩ := (live_iff ..).mp h
    exact Nat.le_of_not_lt fun gt => latest j gt bound m
  · change left.val = 0 ↔ live log seen base cursor.val = [next.val]
    constructor
    · intro empty
      obtain ⟨x,singleton⟩ := List.length_eq_one_iff.mp
        (show (live log seen base cursor.val).length = 1 by omega)
      rw [singleton] at inside
      rw [singleton, List.mem_singleton.mp inside]
    · intro singleton
      rw [singleton,List.length_singleton] at tracks
      omega

-- Clearing the newest pivot must not erase an older, distinct mark.
theorem pop_preserves_count (log : Slice Usize) (seen : Slice Bool)
    (cursor count : Usize) (base : Nat) (distinct : log.val.Nodup)
    (fits : cursor.val ≤ log.val.length)
    (valid : ∀ i, i < cursor.val → log.val[i]!.val < seen.val.length)
    (tracks : count.val = (live log seen base cursor.val).length)
    (pos : 0 < count.val) :
    sat.pop_pivot log seen cursor count ⦃ out =>
      out.1.1.val < cursor.val ∧
      out.1.2.2.val = (live log out.2 base out.1.1.val).length ∧
      (out.1.2.2.val = 0 ↔ live log seen base cursor.val = [out.1.1.val]) ⦄ := by
  apply spec_mono (pop_latest log seen cursor count base fits valid tracks pos)
  rintro ⟨⟨k,x,n⟩,s⟩ post
  simp only at post
  obtain ⟨member,pivot,update,dec,latest,stop⟩ := post
  have before := ((live_iff ..).mp member).2.1
  have old : (live log seen base cursor.val).Nodup := List.nodup_range.filter _
  have next : (live log s base k.val).Nodup := List.nodup_range.filter _
  have unchanged (j : Nat) (lt : j < k.val) : marked log s j ↔ marked log seen j := by
    have diff : x.val ≠ log.val[j]!.val := by
      intro eq
      have same := UScalar.eq_of_val_eq eq
      rw [pivot,getElem!_pos log.val k.val (by omega),getElem!_pos log.val j (by omega)] at same
      exact (Nat.ne_of_lt lt) (distinct.getElem_inj_iff.mp same).symm
    have within := valid j (by omega)
    unfold marked
    rw [update, Slice.set_val_eq, getElem!_pos (seen.val.set x.val false) _ (by simpa using within),
      List.getElem_set_ne diff, getElem!_pos seen.val _ within]
  have perm : (live log s base k.val).Perm ((live log seen base cursor.val).erase k.val) := by
    apply (List.perm_ext_iff_of_nodup next (old.erase _)).mpr
    intro i
    rw [old.mem_erase_iff]
    constructor
    · intro h
      obtain ⟨low,lt,m⟩ := (live_iff ..).mp h
      exact ⟨Nat.ne_of_lt lt, (live_iff ..).mpr ⟨low,by omega,(unchanged i lt).mp m⟩⟩
    · rintro ⟨diff,h⟩
      have lt := Nat.lt_of_le_of_ne (latest i h) diff
      obtain ⟨low,_,m⟩ := (live_iff ..).mp h
      exact (live_iff ..).mpr ⟨low,lt,(unchanged i lt).mpr m⟩
  refine ⟨before,?_,stop⟩
  change n.val = (live log s base k.val).length
  rw [perm.length_eq,List.length_erase_of_mem member]
  omega

-- A replacement cannot re-enter the very bucket being drained.
theorem move_not_trigger (row v : Slice I32) (f : I32)
    (n : 2 ≤ row.val.length) (watched : row.val[0]! = f ∨ row.val[1]! = f)
    (safe : ∀ l ∈ row.val, ValidLiteral v l)
    (trigger : v.val[(variableOf f).val]!.val = -f.val) :
    sat.inspect_watch row v f ⦃ res =>
      ∀ w, res.1.2 = sat.WatchAction.Move w →
        w ≠ f ∧ v.val[(variableOf w).val]!.val ≠ -w.val ⦄ := by
  apply spec_mono (inspect_exact row v f n watched safe)
  intro res h
  obtain ⟨_,r,_,_,act⟩ := h
  intro w moved
  rw [moved] at act
  obtain ⟨_,k,first,lt,_,eq,_⟩ := act
  have free : v.val[(variableOf w).val]!.val ≠ -w.val := by
    rw [eq]
    exact first.2 lt
  exact ⟨fun same => free (same.symm ▸ trigger), free⟩

theorem blocker_exact {A : Type} (ops : sat.Activity A) (event : Usize) (lit : I32)
    (s : sat.Search A) (active : core.ops.range.Range Usize) (w : sat.Watch)
    (nonempty : active.start.val < active.end.val)
    (slot : active.start.val < s.watches.data.val.length)
    (entry : s.watches.data.val[active.start.val] = w)
    (fits : (variableOf w.other).val < s.values.val.length)
    (held : s.values.val[(variableOf w.other).val] = w.other) :
    sat.Search.propagate_watches_loop.body ops event lit s active ⦃ out =>
      ∃ next : Usize, next.val = active.start.val + 1 ∧
        out = cont (s, {active with start := next}) ⦄ := by
  have lt : active.start < active.end := nonempty
  simp only [sat.Search.propagate_watches_loop.body, ite_eq_left lt,
    alloc.vec.Vec.index_slice_index,lift,bind_ok]
  apply spec_bind (alloc.vec.Vec.index_usize_spec s.watches.data active.start slot)
  intro item hw
  rw [entry] at hw
  subst item
  simp only [unsigned_abs_correct,bind_ok]
  apply spec_bind (alloc.vec.Vec.index_usize_spec s.values _ fits)
  intro val hv
  rw [held] at hv
  subst val
  simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
  apply spec_bind (UScalar.add_spec (x := active.start) (y := 1#usize) (by scalar_tac))
  intro next hn
  rw [spec_ok]
  exact ⟨next,by simpa using hn,rfl⟩

theorem queue_empty {A : Type} (ops : sat.Activity A) (s : sat.Search A)
    (empty : s.consumed.val = s.log.val.length) :
    sat.Search.propagate_queue ops s ⦃ out => out = (none,s) ⦄ := by
  unfold sat.Search.propagate_queue sat.Search.propagate_queue_loop
  apply loop.spec_decr_nat (fun _ => 0) (fun t => t = s)
  · intro t eq
    subst t
    have stop : ¬ s.consumed < s.log.len := by scalar_tac
    simp only [sat.Search.propagate_queue_loop.body,ite_eq_right stop,spec_ok]
  · rfl

-- Reference semantics for a first-match case. Branches are evaluated
-- from one common environment, never from a preceding arm's writes.
def fullCase {α : Type} (fallback : Nat → α) : List (Bool × (Nat → α)) → Nat → α
  | [] => fallback
  | (hit,state) :: rest => if hit then state else fullCase fallback rest

def compactCase {α : Type} (k : Nat) (fallback : α) : List (Bool × (Nat → α)) → α
  | [] => fallback
  | (hit,state) :: rest => if hit then state k else compactCase k fallback rest

theorem destination_exact {α : Type} (k : Nat) (fallback : Nat → α)
    (arms : List (Bool × (Nat → α))) :
    compactCase k (fallback k) arms = fullCase fallback arms k := by
  induction arms with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨h,s⟩ := p
    cases h <;> simp [compactCase,fullCase,ih]

theorem case_environment {α : Type} (k : Nat) (prior fallback : Nat → α)
    (arms : List (Bool × (Nat → α)))
    (single : ∀ p ∈ arms, ∀ j, j ≠ k → p.2 j = prior j)
    (other : ∀ j, j ≠ k → fallback j = prior j) :
    (fun j => if j = k then compactCase k (fallback k) arms else prior j) =
      fullCase fallback arms := by
  funext j
  by_cases dst : j = k
  · subst j
    simpa using destination_exact k fallback arms
  rw [ite_eq_right dst]
  induction arms with
  | nil => exact (other j dst).symm
  | cons p tail ih =>
    obtain ⟨h,s⟩ := p
    cases h
    · exact ih (fun p m => single p (List.mem_cons_of_mem _ m))
    · exact (single (true,s) (List.mem_cons_self ..) j dst).symm

open SearchChain

-- The nearest, ties-to-even rule has exactly one result on any positive
-- step size. This proof uses the half-step inequalities, not the division
-- or remainder test of the executable rounding function.
def Nearest (n d q : Nat) :=
  2*n ≤ 2*(d*q) + d ∧ 2*(d*q) ≤ 2*n + d ∧
    ((2*n = 2*(d*q) + d ∨ 2*(d*q) = 2*n + d) → q%2 = 0)

theorem cannot_round_up_twice {n d i j : Nat} (pos : 0 < d)
    (left : Nearest n d i) (right : Nearest n d j) (lt : i < j) : False := by
  have sep := Nat.mul_le_mul_left d lt
  rw [Nat.mul_succ] at sep
  obtain ⟨u,_,tie⟩ := left
  obtain ⟨_,v,tie'⟩ := right
  have eq : j = i + 1 := by
    by_contra ne
    have gap := Nat.mul_le_mul_left d (show i + 1 + 1 ≤ j by omega)
    rw [Nat.mul_succ,Nat.mul_succ] at gap
    omega
  have a := tie (.inl (by omega))
  have b := tie' (.inr (by omega))
  omega

theorem nearest_iff (n d q : Nat) (pos : 0 < d) :
    Nearest n d q ↔ q = nearestEven n d := by
  have h : Nearest n d (nearestEven n d) := rounded_distance n d pos
  refine ⟨fun hq => ?_,fun he => he.symm ▸ h⟩
  exact Nat.le_antisymm (Nat.le_of_not_lt (cannot_round_up_twice pos h hq))
    (Nat.le_of_not_lt (cannot_round_up_twice pos hq h))

def Rounded (n k result : Nat) :=
  let gap := 2^(n.log2 - k - 52)
  ∃ q, Nearest n (2^k * gap) q ∧ result = min infinityUnits (q*gap)

theorem rounded_iff (n k v : Nat) : Rounded n k v ↔ v = roundUnits n k := by
  unfold Rounded roundUnits
  have positive : 0 < 2^k * 2^(n.log2 - k - 52) := by positivity
  simp only [nearest_iff n _ _ positive,exists_eq_left]

-- Encode a finite nonnegative binary64 word in minimum-subnormal units.
def units (word : Nat) :=
  let exponent := word / 2^52
  let mantissa := word % 2^52
  if exponent = 0 then mantissa else (2^52 + mantissa) * 2^(exponent-1)

set_option exponentiation.threshold 4096 in
theorem finite_units (bits : Nat) (finite : bits < 2047 * 2^52) :
    units bits < infinityUnits := by
  simp only [units,infinityUnits]
  have e := (Nat.div_lt_iff_lt_mul (show 0 < 2^52 by decide)).mpr finite
  have bound := Nat.mod_lt bits (show 0 < 2^52 by decide)
  split
  · exact lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by decide))
  · have small : 2^52 + bits%2^52 < 2^53 := by omega
    have mul := Nat.mul_lt_mul_of_pos_right small
      (show 0 < 2^(bits / 2^52 - 1) by positivity)
    rw [← pow_add] at mul
    exact lt_of_lt_of_le mul (Nat.pow_le_pow_right (by decide) (by omega))

theorem add_units (a b z : Nat) :
    Rounded (units a + units b) 0 (units z) ↔ units z = plus64 (units a) (units b) :=
  rounded_iff ..

theorem shrink_units (a z : Nat) (finite : a < 2047 * 2^52) :
    Rounded (units a * 4586997231980143) 351 (units z) ↔ units z = shrink64 (units a) := by
  rw [rounded_iff, shrink64, ite_eq_right (Nat.ne_of_lt (finite_units a finite))]

theorem grow_units (a z : Nat) (finite : a < 2047 * 2^52) :
    Rounded (units a * 4661225614328463) 52 (units z) ↔ units z = grow64 (units a) := by
  rw [rounded_iff, grow64, ite_eq_right (Nat.ne_of_lt (finite_units a finite))]

-- The records carry the observed production inputs and outputs, encoded
-- by to_bits. Only the independently rounded integer result is predicted.
def scoreMatch : String → List Nat → Bool
  | "ADD", [a,b,z] => units z == plus64 (units a) (units b)
  | "INSERT", [a,z] => units z == plus64 (units a) (2^1074)
  | "SCALE", [a,z] => units z == shrink64 (units a)
  | "GROW", [a,z] => units z == grow64 (units a)
  | "BUMP", [a,z] =>
    let next := grow64 (units a)
    units z == if above64 next then shrink64 next else next
  | _, _ => false

theorem add_match (a b z : Nat) :
    scoreMatch "ADD" [a,b,z] = true ↔ Rounded (units a + units b) 0 (units z) := by
  simp [scoreMatch, add_units]

set_option exponentiation.threshold 4096 in
theorem insert_match (a z : Nat) :
    scoreMatch "INSERT" [a,z] = true ↔ Rounded (units a + 2^1074) 0 (units z) := by
  simp [scoreMatch,rounded_iff,plus64]

theorem scale_match (a z : Nat) (finite : a < 2047 * 2^52) :
    scoreMatch "SCALE" [a,z] = true ↔ Rounded (units a * 4586997231980143) 351 (units z) := by
  simp [scoreMatch,shrink_units a z finite]

theorem growth_match (a z : Nat) (finite : a < 2047 * 2^52) :
    scoreMatch "GROW" [a,z] = true ↔ Rounded (units a * 4661225614328463) 52 (units z) := by
  simp [scoreMatch,grow_units a z finite]

theorem bump_match (a z : Nat) (finite : a < 2047 * 2^52) :
    scoreMatch "BUMP" [a,z] = true ↔
      ∃ next, Rounded (units a * 4661225614328463) 52 next ∧
        units z = if above64 next then shrink64 next else next := by
  simp only [scoreMatch, beq_iff_eq, rounded_iff, exists_eq_left]
  rw [grow64, ite_eq_right (Nat.ne_of_lt (finite_units a finite))]

def replay (file : String) : IO Unit := do
  let lines ← IO.FS.lines file
  let mut checks := 0
  let mut rescales := 0
  let mut slots := 0
  let mut adds := 0
  let mut grows := 0
  let mut bumps := 0
  let mut inserted := 0
  for line in lines do
    let kind :: args := line.splitOn " " | throw (IO.userError "empty event")
    if ["ADD","INSERT","SCALE","GROW","BUMP"].contains kind then
      let some bits := args.mapM String.toNat? | throw (IO.userError "bad score word")
      unless bits.all (· < 2047 * 2^52) && scoreMatch kind bits do
        throw (IO.userError s!"score mismatch at {checks}: {line}")
      checks := checks + 1
      if kind == "SCALE" then rescales := rescales + 1
      if kind == "ADD" then adds := adds + 1
      if kind == "INSERT" then inserted := inserted + 1
      if kind == "GROW" then grows := grows + 1
      if kind == "BUMP" then bumps := bumps + 1
    else if kind == "SLOT" then slots := slots + 1
    else unless ["EXPECT","INDEX","ANSWER","MOVE","KEEP","STRESS_END","SORT","UIP"].contains kind do
      throw (IO.userError s!"unknown event {kind}")
  unless rescales > 0 && adds > 0 && slots == adds && bumps > 0 && grows == bumps && inserted ≥ bumps do
    throw (IO.userError "incomplete score stream")
  IO.println s!"> INFO: [scores] {file} checks={checks} scaled={rescales}"

#print axioms swap_exact
#print axioms orient_exact
#print axioms inspect_exact
#print axioms false_excludes
#print axioms exhausted_meaning
#print axioms live_iff
#print axioms pop_latest
#print axioms pop_preserves_count
#print axioms move_not_trigger
#print axioms blocker_exact
#print axioms queue_empty
#print axioms destination_exact
#print axioms case_environment
#print axioms cannot_round_up_twice
#print axioms nearest_iff
#print axioms rounded_iff
#print axioms finite_units
#print axioms add_units
#print axioms shrink_units
#print axioms grow_units
#print axioms add_match
#print axioms insert_match
#print axioms scale_match
#print axioms growth_match
#print axioms bump_match
end Propagation

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected score logs")
  for path in paths do Propagation.replay path
