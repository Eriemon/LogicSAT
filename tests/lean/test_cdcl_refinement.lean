import tests.lean.test_decision_chain

/-! Refinement obligations of the shared SAT and RUP watch arena.
The contents of inactive capacity do not belong to the abstract lists. -/
namespace Refinement
open Solver DecisionChain

structure Span where
  base : Nat
  len : Nat
  cap : Nat

structure Arena (α : Type) where
  endPos : Nat
  spans : Nat → Span
  data : Nat → α

def owns (s : Span) (i : Nat) := s.base ≤ i ∧ i < s.base + s.cap

structure Valid {α : Type} (a : Arena α) : Prop where
  lengths : ∀ i, (a.spans i).len ≤ (a.spans i).cap
  allocated : ∀ i, (a.spans i).base + (a.spans i).cap ≤ a.endPos
  apart : ∀ i j p, i ≠ j → owns (a.spans i) p → ¬owns (a.spans j) p

variable {α : Type}

def entry (a : Arena α) (bucket offset : Nat) : α :=
  a.data ((a.spans bucket).base + offset)

def write {β : Type} (f : Nat → β) (atIndex : Nat) (x : β) :=
  fun i => if i = atIndex then x else f i

def lastOffset (s : Span) := s.base + (s.len - 1)

def take (a : Arena α) (src pos : Nat) : Arena α :=
  let s := a.spans src
  ⟨a.endPos, write a.spans src {s with len := s.len - 1},
    write a.data pos (a.data (lastOffset s))⟩

def doubled (s : Span) := max (2*s.cap) 2

-- Copy from an immutable snapshot before publishing the new span.
def push (a : Arena α) (dst : Nat) (x : α) : Arena α :=
  let s := a.spans dst
  if s.len = s.cap then
    ⟨a.endPos + doubled s, write a.spans dst ⟨a.endPos, s.len + 1, doubled s⟩,
      fun i => if i < a.endPos then a.data i
               else if i < a.endPos + s.len then a.data (s.base + (i-a.endPos)) else x⟩
  else
    ⟨a.endPos, write a.spans dst {s with len := s.len + 1},
      write a.data (s.base + s.len) x⟩

theorem take_valid {a : Arena α} (ok : Valid a) (src pos : Nat) :
    Valid (take a src pos) := by
  have same (i p : Nat) : owns ((take a src pos).spans i) p ↔ owns (a.spans i) p := by
    by_cases h : i = src <;> simp [owns, take, write, h]
  constructor
  · intro i
    have hi := ok.lengths i
    by_cases h : i = src
    · subst i
      simp only [take, write, if_true]
      omega
    · simpa [take, write, h] using hi
  · intro i
    by_cases h : i = src <;> simpa [take, write, h] using ok.allocated i
  · intro i j p ne hi hj
    exact ok.apart i j p ne ((same i p).mp hi) ((same j p).mp hj)

theorem push_valid {a : Arena α} (ok : Valid a) (dst : Nat) (x : α) :
    Valid (push a dst x) := by
  have small := ok.lengths dst
  unfold push
  dsimp only
  split
  next full =>
    constructor
    · intro i
      by_cases h : i = dst
      · subst i
        simp only [write, if_true, doubled]
        omega
      · simpa [write, h] using ok.lengths i
    · intro i
      by_cases h : i = dst
      · simp [write, h]
      · simp only [write, if_neg h]
        exact Nat.le_trans (ok.allocated i) (Nat.le_add_right _ _)
    · intro i j p ne hi hj
      have left := ok.allocated i
      have right := ok.allocated j
      by_cases h : i = dst
      · have h' : j ≠ dst := by omega
        simp only [owns, write, if_pos h, if_neg h'] at hi hj
        omega
      · by_cases h' : j = dst
        · simp only [owns, write, if_pos h', if_neg h] at hi hj
          omega
        · exact ok.apart i j p ne (by simpa [write,h] using hi) (by simpa [write,h'] using hj)
  next free =>
    constructor
    · intro i
      by_cases h : i = dst
      · subst i
        simp only [write, if_true]
        omega
      · simpa [write, h] using ok.lengths i
    · intro i
      by_cases h : i = dst <;> simpa [write, h] using ok.allocated i
    · intro i j p ne hi hj
      apply ok.apart i j p ne
      · by_cases h : i = dst <;> simpa [owns, write, h] using hi
      · by_cases h : j = dst <;> simpa [owns, write, h] using hj

theorem push_destination (a : Arena α) (d : Nat) (x : α) :
    ((push a d x).spans d).len = (a.spans d).len + 1 ∧
    entry (push a d x) d (a.spans d).len = x ∧
    ∀ i < (a.spans d).len, entry (push a d x) d i = entry a d i := by
  unfold push
  dsimp only
  split
  · have ge (i : Nat) : ¬a.endPos + i < a.endPos := by omega
    have off (i : Nat) : a.endPos + i - a.endPos = i := by omega
    simp [entry, write, ge, off]
    intro i hi
    first | omega | simp_all
  · simp [entry, write]
    intro i hi
    simp [Nat.ne_of_lt hi]

theorem push_other {a : Arena α} (ok : Valid a) (d : Nat) (x : α)
    (b : Nat) (ne : b ≠ d) :
    (push a d x).spans b = a.spans b ∧
      ∀ i < (a.spans b).len, entry (push a d x) b i = entry a b i := by
  have bound := ok.allocated b
  have len := ok.lengths b
  have ld := ok.lengths d
  unfold push
  dsimp only
  split
  · refine ⟨by simp [write, ne], ?_⟩
    intro i hi
    simp only [entry, write, if_neg ne]
    rw [if_pos (by omega : (a.spans b).base + i < a.endPos)]
  next space =>
    refine ⟨by simp [write, ne], ?_⟩
    intro i hi
    have sep : (a.spans b).base + i ≠ (a.spans d).base + (a.spans d).len := by
      intro eq
      exact ok.apart b d _ ne (show owns (a.spans b) ((a.spans b).base+i) by unfold owns; omega)
        (by unfold owns; omega)
    simp [entry, write, ne, sep]

def move (a : Arena α) (src pos dst : Nat) :=
  push (take a src pos) dst (a.data pos)

-- The source prefix is unchanged, the tail fills the hole, and its old
-- final physical slot is no longer live. The caller must revisit the hole.
theorem move_source {a : Arena α} (ok : Valid a) (s p d : Nat) (ne : s ≠ d)
    (lo : (a.spans s).base ≤ p) (hi : p < (a.spans s).base + (a.spans s).len) :
    Valid (move a s p d) ∧
    ((move a s p d).spans s).len + 1 = (a.spans s).len ∧
    ∀ i < (a.spans s).len - 1, entry (move a s p d) s i =
      if (a.spans s).base + i = p then a.data (lastOffset (a.spans s)) else entry a s i := by
  have h := take_valid ok s p
  have other := push_other h d (a.data p) s ne
  refine ⟨push_valid h d _, ?_, ?_⟩
  · unfold move
    rw [other.1]
    simp only [take, write, if_true]
    omega
  · intro i bound
    unfold move
    rw [other.2 i (by simpa [take, write] using bound)]
    simp [entry, take, write]

theorem move_others {a : Arena α} (ok : Valid a) (s p d : Nat)
    (lo : (a.spans s).base ≤ p) (hi : p < (a.spans s).base + (a.spans s).len)
    (b : Nat) (ne : b ≠ s) :
    ((move a s p d).spans b).len = (a.spans b).len + (if b = d then 1 else 0) ∧
    (∀ i < (a.spans b).len, entry (move a s p d) b i = entry a b i) ∧
    (b = d → entry (move a s p d) b (a.spans b).len = a.data p) := by
  let t := take a s p
  have span : t.spans b = a.spans b := by simp [t, take, write, ne]
  have prev (i : Nat) (h : i < (a.spans b).len) : entry t b i = entry a b i := by
    have sep : (a.spans b).base + i ≠ p := by
      have bs := ok.lengths s
      have bb := ok.lengths b
      intro eq
      exact ok.apart b s p ne (by unfold owns; omega) (by unfold owns; omega)
    simp [entry, t, take, write, ne, sep]
  change ((push t d (a.data p)).spans b).len = _ ∧ _
  by_cases eq : b = d
  · subst d
    have target := push_destination t b (a.data p)
    refine ⟨by rw [target.1, span, if_pos rfl], ?_, ?_⟩
    · intro i h
      exact (target.2.2 i (by rw [span]; exact h)).trans (prev i h)
    · intro _
      rw [span] at target
      exact target.2.1
  · have other := push_other (take_valid ok s p) d (a.data p) b eq
    change (push t d (a.data p)).spans b = t.spans b ∧ _ at other
    refine ⟨by rw [other.1, span, if_neg eq, Nat.add_zero], ?_, by simp [eq]⟩
    intro i h
    exact (other.2 i (by simpa [take, write, ne] using h)).trans (prev i h)

-- A cut contains false literals. The current level is visited in reverse
-- assignment order. Lower-level literals may remain in any order.
def dropPivot (p : Lit) (c : Row) := c.filter (· != p)

theorem drop_mem (p l : Lit) (c : Row) : l ∈ dropPivot p c ↔ l ∈ c ∧ l ≠ p := by
  simp [dropPivot]

theorem pivot_step {f : DB} {p : Lit} {c reason : Row}
    (cut : Learned f c) (why : Learned f (neg p :: reason)) :
    Learned f (dropPivot p c ++ reason) := by
  have left : Learned f (p :: dropPivot p c) := by
    apply Learned.rearrange cut
    intro l mem
    by_cases eq : l = p
    · exact List.mem_cons.mpr (.inl eq)
    · exact List.mem_cons_of_mem _ ((drop_mem ..).mpr ⟨mem, eq⟩)
  exact Learned.resolve left why

-- A root-level omission is justified by the derived opposite unit.
theorem root_omit {f : DB} {p : Lit} {c : Row}
    (cut : Learned f c) (unit : Learned f [neg p]) : Learned f (dropPivot p c) := by
  simpa using pivot_step cut unit

-- Use the current cut, never a stale copy from before minimization.
theorem minimize {f : DB} {p : Lit} {c reason : Row}
    (cut : Learned f c) (why : Learned f (neg p :: reason))
    (covered : ∀ l ∈ reason, l ∈ dropPivot p c) : Learned f (dropPivot p c) := by
  apply Learned.rearrange (pivot_step cut why)
  intro l mem
  exact (List.mem_append.mp mem).elim id (covered l)

def live (top : Lit → Prop) (c pending : Row) :=
  ∀ l ∈ c, top l → l ∈ pending

-- The earliest decision has no reason. It can never be selected for
-- resolution while another literal of this level remains.
def chronological (f : DB) (top : Lit → Prop) (why : Lit → Row) : Row → Prop
  | [] => True
  | p :: ps => top p ∧ p ∉ ps ∧
    (ps ≠ [] → Learned f (neg p :: why p) ∧ live top (why p) ps) ∧
    chronological f top why ps

theorem chronological_top {f : DB} {top : Lit → Prop} {why : Lit → Row} {ps : Row}
    (order : chronological f top why ps) (q : Lit) (mem : q ∈ ps) : top q := by
  induction ps with
  | nil => simp at mem
  | cons r rs ih =>
    rcases List.mem_cons.mp mem with eq | h
    · exact eq.symm ▸ order.1
    · exact ih order.2.2.2 h

def analyze (why : Lit → Row) (c : Row) : Row → Option (Lit × Row)
  | [] => none
  | p :: ps =>
    if p ∈ c then
      if ps.any (fun q => decide (q ∈ c)) then
        analyze why (dropPivot p c ++ why p) ps
      else some (p, dropPivot p c)
    else analyze why c ps

def asserting (f : DB) (top : Lit → Prop) (l : Lit) (tail : Row) : Prop :=
  Learned f (l :: tail) ∧ top l ∧ ∀ k ∈ tail, ¬top k

-- At each resolution the pivot is the latest surviving variable. Stop
-- at the first singleton frontier, not after resolving through the UIP.
theorem first_uip (f : DB) (top : Lit → Prop) (why : Lit → Row) (c pending : Row)
    (order : chronological f top why pending) (cut : Learned f c)
    (covered : live top c pending) (nonempty : ∃ l ∈ c, top l) :
    ∃ l tail, analyze why c pending = some (l,tail) ∧ asserting f top l tail := by
  induction pending generalizing c with
  | nil =>
    obtain ⟨l, h, ht⟩ := nonempty
    exact False.elim (List.not_mem_nil (covered l h ht))
  | cons p ps ih =>
    obtain ⟨hp, nd, reason, rest⟩ := order
    rw [analyze]
    split
    next hit =>
      split
      next more =>
        obtain ⟨q, inPs, hq⟩ := List.any_eq_true.mp more
        have mem := of_decide_eq_true hq
        have ne : q ≠ p := fun eq => nd (eq ▸ inPs)
        have notNil : ps ≠ [] := by intro he; simp [he] at inPs
        obtain ⟨pr, older⟩ := reason notNil
        apply ih _ rest (pivot_step cut pr)
        · intro k h ht
          rcases List.mem_append.mp h with h | h
          · obtain ⟨hc, diff⟩ := (drop_mem ..).mp h
            exact (List.mem_cons.mp (covered k hc ht)).resolve_left diff
          · exact older k h ht
        · exact ⟨q, List.mem_append_left _ ((drop_mem ..).mpr ⟨mem,ne⟩),
            chronological_top rest q inPs⟩
      next last =>
        refine ⟨p, dropPivot p c, rfl, ?_, hp, ?_⟩
        · apply Learned.rearrange cut
          intro k h
          by_cases eq : k = p
          · exact List.mem_cons.mpr (.inl eq)
          · exact List.mem_cons_of_mem _ ((drop_mem ..).mpr ⟨h,eq⟩)
        · intro k h ht
          obtain ⟨mem, diff⟩ := (drop_mem ..).mp h
          have here := (List.mem_cons.mp (covered k mem ht)).resolve_left diff
          exact last (List.any_eq_true.mpr ⟨k, here, decide_eq_true mem⟩)
    next skip =>
      apply ih c rest cut _ nonempty
      intro k h ht
      exact (List.mem_cons.mp (covered k h ht)).resolve_left (fun eq => skip (eq ▸ h))

def jump (level : Lit → Nat) : Row → Nat
  | [] => 0
  | l :: ls => max (level l) (jump level ls)

theorem jump_le (level : Lit → Nat) (ls : Row) (b : Nat) :
    jump level ls ≤ b ↔ ∀ l ∈ ls, level l ≤ b := by
  induction ls with
  | nil => simp [jump]
  | cons l ls ih => simp [jump, Nat.max_le, ih]

theorem backjump_asserts {f : DB} (level : Lit → Nat) (depth : Nat)
    (positive : depth > 0) (l : Lit) (tail : Row)
    (result : asserting f (fun k => level k = depth) l tail)
    (levels : ∀ k ∈ tail, level k ≤ depth) :
    jump level tail < depth ∧ jump level tail < level l ∧
    (∀ v, sat v f → tail.any (val v) = false → val v l = true) := by
  have bound : jump level tail ≤ depth-1 := by
    apply (jump_le ..).mpr
    intro k mem
    have ne : level k ≠ depth := result.2.2 k mem
    have := levels k mem
    omega
  have levelL : level l = depth := result.2.1
  refine ⟨by omega, by omega, ?_⟩
  intro v model rest
  have hit := learned_true result.1 model
  simpa only [List.any_cons, rest, Bool.or_false] using hit

-- Incremental solving. A mark records the old trail at the requested
-- variable. A reused decision must match its literal, not just its variable.
structure Mark where
  requested : Lit
  assigned : Option Lit
  level : Nat
  implied : Bool

def requestPrefix : Nat → List Mark → Nat
  | k, [] => k
  | k, m :: ms =>
    if m.assigned ≠ some m.requested then k
    else if m.level ≤ k then requestPrefix k ms
    else if m.level = k+1 ∧ m.implied = false then requestPrefix (k+1) ms
    else k

def decisionAt (m : Mark) (depth : Nat) :=
  m.level = depth ∧ m.implied = false ∧ m.assigned = some m.requested

theorem prefix_covered (k : Nat) (ms : List Mark) :
    k ≤ requestPrefix k ms ∧
    ∀ i, k < i → i ≤ requestPrefix k ms → ∃ m ∈ ms, decisionAt m i := by
  induction ms generalizing k with
  | nil => simp [requestPrefix]
  | cons m ms ih =>
    rw [requestPrefix]
    split
    next => exact ⟨Nat.le_refl _, by intros; omega⟩
    next same =>
      split
      next =>
        refine ⟨(ih k).1, ?_⟩
        intro i gt le
        obtain ⟨w, hw, atI⟩ := (ih k).2 i gt le
        exact ⟨w, List.mem_cons_of_mem _ hw, atI⟩
      next =>
        split
        next step =>
          refine ⟨Nat.le_trans (Nat.le_succ k) (ih (k+1)).1, ?_⟩
          intro i gt le
          by_cases eq : i = k+1
          · exact ⟨m, List.mem_cons_self .., step.1.trans eq.symm, step.2, by simpa using same⟩
          · obtain ⟨w, hw, atI⟩ := (ih (k+1)).2 i (by omega) le
            exact ⟨w, List.mem_cons_of_mem _ hw, atI⟩
        next => exact ⟨Nat.le_refl _, by intros; omega⟩

theorem retained_decisions (ms : List Mark) (decision : Nat → Lit)
    (old : ∀ m ∈ ms, decisionAt m m.level → decision m.level = m.requested)
    (v : Val) (requested : agrees v (ms.map Mark.requested)) :
    ∀ i, 0 < i → i ≤ requestPrefix 0 ms → val v (decision i) = true := by
  intro i pos bound
  obtain ⟨m, mem, atI⟩ := (prefix_covered 0 ms).2 i pos bound
  have eq := atI.1
  subst i
  rw [old m mem atI]
  exact requested _ (List.mem_map.mpr ⟨m, mem, rfl⟩)

-- Permanent learning is checked against a database with no temporary units.
inductive Persistent (base : DB) : DB → Prop where
  | start : Persistent base base
  | add {f : DB} {c : Row} (earlier : Persistent base f) (verified : RUP f c) :
      Persistent base (c :: f)

theorem permanent_exact {base db : DB} (steps : Persistent base db) (v : Val) :
    sat v db ↔ sat v base := by
  induction steps with
  | start => rfl
  | add _ proof ih =>
    rw [sat_cons, ← ih]
    exact ⟨And.right, fun h => ⟨rup_sound proof h, h⟩⟩

def queryModel (base : DB) (units : Row) (v : Val) := sat v base ∧ agrees v units

theorem across_queries {base db : DB} (steps : Persistent base db) (units : Row) (v : Val) :
    queryModel db units v ↔ queryModel base units v := by
  simp only [queryModel, permanent_exact steps]

theorem rejected_query {base db : DB} (steps : Persistent base db) (units : Row)
    (checked : RUP db (units.map neg)) : ¬∃ v, queryModel base units v := by
  rintro ⟨v, h, agreesWith⟩
  have hit := rup_sound checked ((permanent_exact steps v).mpr h)
  obtain ⟨l, hl, truth⟩ := List.any_eq_true.mp hit
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  simp [neg_val, agreesWith x hx] at truth

theorem base_conflict {base db : DB} (steps : Persistent base db)
    (checked : RUP db []) (units : Row) : ¬∃ v, queryModel base units v := by
  rintro ⟨v, h, _⟩
  have hit := rup_sound checked ((permanent_exact steps v).mpr h)
  simp at hit

-- An inconsistent temporary query does not imply a permanent contradiction.
example : (∃ v, queryModel [] [] v) ∧
    ¬∃ v, queryModel [] [(1,false), (1,true)] v := by
  constructor
  · exact ⟨fun _ => false, by simp [queryModel,sat,agrees]⟩
  · rintro ⟨v, _, h⟩
    have a := h (1,false) (by simp)
    have b := h (1,true) (by simp)
    cases hv : v 1 <;> simp [val,hv] at a b

example : requestPrefix 0 [⟨(4,false),some (4,false),1,false⟩,
    ⟨(2,true),some (2,true),1,true⟩, ⟨(7,true),some (7,true),3,false⟩] = 1 := by decide

-- A conflict cut can be a database row, or the result of eliminating
-- proven root units. Reasons of implications must point to earlier levels
-- or to earlier assignments of this level.
theorem result_member (why : Lit → Row) (c pending : Row) (l : Lit) (tail : Row)
    (ok : analyze why c pending = some (l,tail)) : l ∈ pending := by
  induction pending generalizing c with
  | nil => simp [analyze] at ok
  | cons p ps ih =>
    rw [analyze] at ok
    split at ok
    · split at ok
      · exact List.mem_cons_of_mem _ (ih _ ok)
      · have eq := congrArg Prod.fst (Option.some.inj ok)
        exact List.mem_cons.mpr (.inl eq.symm)
    · exact List.mem_cons_of_mem _ (ih _ ok)

-- Unassigned variables may have stale levels after rewind. Only members
-- of the live frontier are used to justify the returned level and tail.
theorem uip_propagates (f : DB) (level : Lit → Nat) (depth : Nat)
    (positive : 0 < depth) (why : Lit → Row) (c pending : Row)
    (order : chronological f (fun k => depth ≤ level k) why pending)
    (cut : Learned f c) (covered : live (fun k => depth ≤ level k) c pending)
    (nonempty : ∃ l ∈ c, depth ≤ level l) (current : ∀ l ∈ pending, level l = depth) :
    ∃ l tail, analyze why c pending = some (l,tail) ∧
      Learned f (l :: tail) ∧ level l = depth ∧ jump level tail < depth ∧
      (∀ v, sat v f → tail.any (val v) = false → val v l = true) := by
  obtain ⟨l, tail, found, result⟩ := first_uip f _ why c pending order cut covered nonempty
  have lvl := current l (result_member _ _ _ _ _ found)
  have below (k : Lit) (mem : k ∈ tail) : level k < depth :=
    Nat.lt_of_not_ge (result.2.2 k mem)
  have asserted : asserting f (fun k => level k = depth) l tail :=
    ⟨result.1, lvl, fun k h => Nat.ne_of_lt (below k h)⟩
  have jp := backjump_asserts level depth positive l tail asserted
    (fun k h => Nat.le_of_lt (below k h))
  exact ⟨l, tail, found, result.1, lvl, jp.1, jp.2.2⟩

-- The original table may have empty spans that share an offset.
-- Live entries cannot alias even if src and dst are adjacent.
theorem moved_exact {a : Arena α} (ok : Valid a) (s p d : Nat) (ne : s ≠ d)
    (lo : (a.spans s).base ≤ p) (hi : p < (a.spans s).base + (a.spans s).len) :
    Valid (move a s p d) ∧
    ((move a s p d).spans s).len + 1 = (a.spans s).len ∧
    ((move a s p d).spans d).len = (a.spans d).len + 1 ∧
    entry (move a s p d) d (a.spans d).len = a.data p ∧
    (∀ b, b ≠ s → ∀ i < (a.spans b).len, entry (move a s p d) b i = entry a b i) := by
  have src := move_source ok s p d ne lo hi
  have dst := move_others ok s p d lo hi d (Ne.symm ne)
  exact ⟨src.1, src.2.1, by simpa using dst.1, dst.2.2 rfl,
    fun b h => (move_others ok s p d lo hi b h).2.1⟩

#print axioms take_valid
#print axioms push_valid
#print axioms push_destination
#print axioms push_other
#print axioms move_source
#print axioms move_others
#print axioms drop_mem
#print axioms pivot_step
#print axioms root_omit
#print axioms minimize
#print axioms chronological_top
#print axioms first_uip
#print axioms jump_le
#print axioms backjump_asserts
#print axioms prefix_covered
#print axioms retained_decisions
#print axioms permanent_exact
#print axioms across_queries
#print axioms rejected_query
#print axioms base_conflict
#print axioms result_member
#print axioms uip_propagates
#print axioms moved_exact
end Refinement
