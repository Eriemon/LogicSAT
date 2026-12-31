import tests.lean.test_solver

/-! A complete reference decision procedure with checked RTL elaboration.
It reuses the gate templates extracted by test_solver. The production
mutable CDCL implementation is checked separately through its replies. -/
namespace DecisionChain
open Solver

-- Commit a literal. Keep the original signed variable numbers for replay.
def setLit (v : Val) (l : Lit) : Val := assign v l.1 (!l.2)

def residual (l : Lit) : DB → DB
  | [] => []
  | c :: cs =>
    if l ∈ c then residual l cs
    else c.filter (fun k => k.1 != l.1) :: residual l cs

theorem sat_cons (v : Val) (c : Row) (cs : DB) :
    sat v (c :: cs) ↔ c.any (val v) = true ∧ sat v cs := by
  simp [sat]

theorem assigned_true (l : Lit) (v : Val) : val (setLit v l) l = true := by
  simp [val, setLit, assign]

theorem setLit_id (v : Val) (l : Lit) (h : val v l = true) : setLit v l = v := by
  have hv : (!l.2) = v l.1 := by
    unfold val at h
    cases h₁ : v l.1 <;> cases h₂ : l.2 <;> simp_all
  funext i
  by_cases he : i = l.1 <;> simp [he, setLit, assign, hv]

theorem filter_exact (v : Val) (c : Row) (l : Lit) (absent : l ∉ c) :
    (c.filter (fun k => k.1 != l.1)).any (val v) = true ↔
    c.any (val (setLit v l)) = true := by
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, mem, yes⟩
    obtain ⟨hc, ne⟩ := List.mem_filter.mp mem
    have diff : k.1 ≠ l.1 := by simpa using ne
    exact ⟨k, hc, by simpa [val, setLit, assign, diff] using yes⟩
  · rintro ⟨k, mem, yes⟩
    have diff : k.1 ≠ l.1 := by
      intro eq
      have ne : k.2 ≠ l.2 := fun e => absent ((Prod.ext eq e : k = l) ▸ mem)
      simp only [val, setLit, assign, if_pos eq] at yes
      cases h₁ : k.2 <;> cases h₂ : l.2 <;> simp_all
    exact ⟨k, List.mem_filter.mpr ⟨mem, by simpa using diff⟩,
      by simpa [val, setLit, assign, diff] using yes⟩

theorem residual_exact (f : DB) (l : Lit) (v : Val) :
    sat v (residual l f) ↔ sat (setLit v l) f := by
  induction f with
  | nil => simp [residual, sat]
  | cons c cs ih =>
    rw [residual, sat_cons]
    split
    next h =>
      have hc : c.any (val (setLit v l)) = true :=
        List.any_eq_true.mpr ⟨l, h, assigned_true l v⟩
      simp [hc, ih]
    next h => rw [sat_cons, filter_exact v c l h, ih]

def HasModel (f : DB) := ∃ v, sat v f

theorem take_branch {f : DB} {l : Lit} {v : Val} (follows : val v l = true)
    (ok : sat v f) : sat v (residual l f) := by
  rw [residual_exact, setLit_id _ _ follows]
  exact ok

theorem unit_exact (f : DB) (l : Lit) (unit : [l] ∈ f) :
    HasModel f ↔ HasModel (residual l f) := by
  constructor
  · rintro ⟨v, hv⟩
    have hit : val v l = true := by simpa using hv [l] unit
    exact ⟨v, take_branch hit hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, (residual_exact f l v).mp hv⟩

theorem branch_exact (f : DB) (l : Lit) :
    HasModel f ↔ HasModel (residual l f) ∨ HasModel (residual (neg l) f) := by
  constructor
  · rintro ⟨v, hv⟩
    cases h : val v l with
    | true => exact Or.inl ⟨v, take_branch h hv⟩
    | false => exact Or.inr ⟨v, take_branch (by simp [neg_val, h]) hv⟩
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
    · exact ⟨_, (residual_exact f l v).mp hv⟩
    · exact ⟨_, (residual_exact f (neg l) v).mp hv⟩

def unitLit : DB → Option Lit
  | [] => none
  | [l] :: _ => some l
  | _ :: cs => unitLit cs

theorem unit_mem (f : DB) (x : Lit) (h : unitLit f = some x) : [x] ∈ f := by
  induction f with
  | nil => simp [unitLit] at h
  | cons c cs ih =>
    match c with
    | [] | _ :: _ :: _ => exact List.mem_cons_of_mem _ (ih h)
    | [k] =>
      have eq : k = x := Option.some.inj h
      simp [eq]

-- Fuel is for the reference procedure only. Count literal occurrences.
def mass (f : DB) := f.flatten.length

theorem mass_cons (c : Row) (cs : DB) : mass (c :: cs) = c.length + mass cs := by
  simp [mass]

theorem mass_le (l : Lit) (cs : DB) : mass (residual l cs) ≤ mass cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [residual, mass_cons]
    split
    · omega
    · rw [mass_cons]
      exact Nat.add_le_add (List.length_filter_le _ _) ih

theorem mass_unit (l : Lit) (f : DB) (h : [l] ∈ f) :
    mass (residual l f) < mass f := by
  induction f with
  | nil => simp at h
  | cons c cs ih =>
    rw [residual, mass_cons]
    rcases List.mem_cons.mp h with eq | tail
    · subst c
      simp only [List.mem_singleton, if_true, List.length_cons, List.length_nil]
      have := mass_le l cs
      omega
    · have lt := ih tail
      split
      · omega
      · rw [mass_cons]
        exact Nat.add_lt_add_of_le_of_lt (List.length_filter_le _ _) lt

theorem mass_branch (l x : Lit) (xs : Row) (cs : DB) (eq : x.1 = l.1) :
    mass (residual l ((x :: xs) :: cs)) < mass ((x :: xs) :: cs) := by
  have tail := mass_le l cs
  rw [residual, mass_cons, List.length_cons]
  split
  · omega
  · rw [mass_cons]
    simp only [List.filter_cons, eq, bne_self_eq_false, Bool.false_eq_true, if_false]
    have := List.length_filter_le (fun k : Lit => k.1 != l.1) xs
    omega

inductive Answer where
  | model (v : Val)
  | unsat
  | unknown

def liftAnswer (l : Lit) : Answer → Answer
  | .model v => .model (setLit v l)
  | .unsat => .unsat
  | .unknown => .unknown

-- No UNKNOWN is allowed to close a negative branch.
def solve : Nat → DB → Answer
  | _, [] => .model (fun _ => false)
  | _, [] :: _ => .unsat
  | 0, (_ :: _) :: _ => .unknown
  | n+1, (x :: xs) :: cs =>
    let f := (x :: xs) :: cs
    match unitLit f with
    | some l => liftAnswer l (solve n (residual l f))
    | none =>
      match solve n (residual x f) with
      | .model v => .model (setLit v x)
      | .unknown => .unknown
      | .unsat => liftAnswer (neg x) (solve n (residual (neg x) f))

def Sound (f : DB) : Answer → Prop
  | .model v => sat v f
  | .unsat => ¬HasModel f
  | .unknown => True

theorem lift_sound (f : DB) (l : Lit) (a : Answer)
    (necessary : HasModel f → HasModel (residual l f))
    (ok : Sound (residual l f) a) : Sound f (liftAnswer l a) := by
  cases a with
  | model v => exact (residual_exact f l v).mp ok
  | unsat => exact fun h => ok (necessary h)
  | unknown => trivial

theorem solve_sound (n : Nat) (f : DB) : Sound f (solve n f) := by
  induction n generalizing f with
  | zero =>
    match f with
    | [] => simp [solve, Sound, sat]
    | [] :: _ => simp [solve, Sound, HasModel, sat_cons]
    | (_ :: _) :: _ => trivial
  | succ n ih =>
    match f with
    | [] => simp [solve, Sound, sat]
    | [] :: _ => simp [solve, Sound, HasModel, sat_cons]
    | (x :: xs) :: cs =>
      let db := (x :: xs) :: cs
      rw [solve]
      split
      next l h => exact lift_sound db l _ (unit_exact db l (unit_mem db l h)).mp (ih _)
      next =>
        have first := ih (residual x db)
        change Sound db (match solve n (residual x db) with
          | .model v => .model (setLit v x)
          | .unknown => .unknown
          | .unsat => liftAnswer (neg x) (solve n (residual (neg x) db)))
        cases h : solve n (residual x db) with
        | model v =>
          rw [h] at first
          exact (residual_exact db x v).mp first
        | unknown => trivial
        | unsat =>
          rw [h] at first
          exact lift_sound db (neg x) _ (fun hm =>
            ((branch_exact db x).mp hm).resolve_left first) (ih _)

theorem solve_complete (n : Nat) (f : DB) (enough : mass f ≤ n) :
    solve n f ≠ .unknown := by
  induction n generalizing f with
  | zero =>
    match f with
    | [] => simp [solve]
    | [] :: _ => simp [solve]
    | (x :: xs) :: cs => simp [mass] at enough
  | succ n ih =>
    match f with
    | [] => simp [solve]
    | [] :: _ => simp [solve]
    | (x :: xs) :: cs =>
      let db := (x :: xs) :: cs
      have lifted (l : Lit) (lt : mass (residual l db) < mass db) :
          liftAnswer l (solve n (residual l db)) ≠ .unknown := by
        have ok := ih (residual l db) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt enough))
        cases h : solve n (residual l db) with
        | model | unsat => simp [liftAnswer]
        | unknown => exact False.elim (ok h)
      rw [solve]
      split
      next l h => exact lifted l (mass_unit l db (unit_mem db l h))
      next =>
        have ok := ih (residual x db)
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (mass_branch x x xs cs rfl) enough))
        have other := lifted (neg x) (mass_branch _ x xs cs rfl)
        change (match solve n (residual x db) with
          | .model v => Answer.model (setLit v x)
          | .unknown => .unknown
          | .unsat => liftAnswer (neg x) (solve n (residual (neg x) db))) ≠ .unknown
        cases h : solve n (residual x db) with
        | model => simp
        | unknown => exact False.elim (ok h)
        | unsat => exact other

def search (f : DB) : Answer := solve (mass f) f

theorem search_exact (f : DB) : search f = .unsat ↔ ¬HasModel f := by
  have sound := solve_sound (mass f) f
  have done := solve_complete (mass f) f (Nat.le_refl _)
  unfold search
  cases h : solve (mass f) f with
  | unknown => exact False.elim (done h)
  | model v =>
    rw [h] at sound
    exact iff_of_false (by simp) (fun no => no ⟨v, sound⟩)
  | unsat =>
    rw [h] at sound
    exact iff_of_true rfl sound

-- Single-bit RTL after width resolution. The inputs of the generated net
-- start at 2; variable 1 is the shared true terminal.
inductive Wire where
  | pin (i : Nat)
  | bit (b : Bool)
  | inv (e : Wire)
  | bin (parity : Bool) (a b : Wire)
deriving Repr

def value (x : Val) : Wire → Bool
  | .pin i => x i
  | .bit b => b
  | .inv e => !(value x e)
  | .bin p a b =>
    if p then (value x a != value x b) else value x a && value x b

def need : Wire → Nat
  | .pin i => i+3
  | .bit _ => 2
  | .inv e => need e
  | .bin _ a b => max (need a) (need b)

structure Net where
  out : Lit
  gates : List Gate
  next : Nat

def lower (start : Nat) : Wire → Net
  | .pin i => ⟨(i+2, false), [], start⟩
  | .bit b => ⟨(1, !b), [], start⟩
  | .inv e =>
    let a := lower start e
    ⟨neg a.out, a.gates, a.next⟩
  | .bin p a b =>
    let left := lower start a
    let right := lower left.next b
    let out := (right.next, false)
    ⟨out, ⟨p, left.out, right.out, out⟩ :: (right.gates ++ left.gates), right.next+1⟩

def pins (v : Val) : Val := fun i => v (i+2)

-- All outputs lie in the freshly allocated interval. Both inputs of a
-- gate are strictly older than the gate itself.
def rangeOK (s t : Nat) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, s ≤ g.y.1 ∧ g.y.1 < t ∧ g.a.1 < g.y.1 ∧ g.b.1 < g.y.1

theorem earlier_fresh (s t : Nat) (gs : List Gate) (bounds : rangeOK s t gs)
    (j : Nat) (hj : t ≤ j) : ∀ g ∈ gs, freshFor j g := by
  intro g hg
  obtain ⟨_, h₁, h₂, h₃⟩ := bounds g hg
  unfold freshFor
  omega

theorem ordered_append (newer older : List Gate)
    (a : ordered newer) (b : ordered older)
    (disjoint : ∀ g ∈ newer, ∀ h ∈ older, freshFor g.y.1 h) :
    ordered (newer ++ older) := by
  induction newer with
  | nil => exact b
  | cons g gs ih =>
    obtain ⟨ha, hb, fresh, rest⟩ := a
    refine ⟨ha, hb, ?_, ih rest (fun k hk => disjoint k (by simp [hk]))⟩
    intro h mem
    rcases List.mem_append.mp mem with left | right
    · exact fresh h left
    · exact disjoint g (by simp) h right

structure Correct (s : Nat) (e : Wire) (c : Net) : Prop where
  grows : s ≤ c.next
  result : c.out.1 < c.next
  scope : rangeOK s c.next c.gates
  topo : ordered c.gates
  semantics : ∀ v, v 1 = true → conforms v c.gates → val v c.out = value (pins v) e

theorem lower_correct (s : Nat) (e : Wire) (room : need e ≤ s) :
    Correct s e (lower s e) := by
  induction e generalizing s with
  | pin i =>
    simp only [need] at room
    exact ⟨Nat.le_refl _, room, by simp [lower, rangeOK], by trivial,
      by intros; simp [lower, val, pins, value]⟩
  | bit b =>
    simp only [need] at room
    exact ⟨Nat.le_refl _, room, by simp [lower, rangeOK], by trivial,
      by intro v hv _; cases b <;> simp [lower, val, hv, value]⟩
  | inv e ih =>
    have a := ih s room
    refine ⟨a.grows, a.result, a.scope, a.topo, ?_⟩
    intro v hv ok
    simp only [lower, value, neg_val, a.semantics v hv ok]
  | bin p e f he hf =>
    obtain ⟨re, rf⟩ := Nat.max_le.mp room
    let l := lower s e
    let r := lower l.next f
    have le : Correct s e l := he _ re
    have ri : Correct l.next f r := hf _ (Nat.le_trans rf le.grows)
    have sr := Nat.le_trans le.grows ri.grows
    have lr := Nat.lt_of_lt_of_le le.result ri.grows
    have combined : rangeOK s r.next (r.gates ++ l.gates) := by
      intro g mem
      rcases List.mem_append.mp mem with new | old
      · obtain ⟨h, rest⟩ := ri.scope g new
        exact ⟨Nat.le_trans le.grows h, rest⟩
      · obtain ⟨h, h', rest⟩ := le.scope g old
        exact ⟨h, Nat.lt_of_lt_of_le h' ri.grows, rest⟩
    let gate : Gate := ⟨p, l.out, r.out, (r.next, false)⟩
    change Correct s (.bin p e f) ⟨gate.y, gate :: (r.gates ++ l.gates), r.next+1⟩
    refine ⟨Nat.le.step sr, Nat.lt_succ_self _, ?_, ?_, ?_⟩
    · intro g mem
      rcases List.mem_cons.mp mem with eq | rest
      · subst g
        exact ⟨sr, Nat.lt_succ_self _, lr, ri.result⟩
      · obtain ⟨h, h', other⟩ := combined g rest
        exact ⟨h, Nat.lt_succ_of_lt h', other⟩
    · refine ⟨Nat.ne_of_lt lr, Nat.ne_of_lt ri.result,
        earlier_fresh s r.next _ combined _ (Nat.le_refl _), ?_⟩
      exact ordered_append _ _ ri.topo le.topo
        (fun g mem => earlier_fresh _ _ _ le.scope _ (ri.scope g mem).1)
    · intro v one ok
      have a := le.semantics v one (fun g h =>
        ok g (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
      have b := ri.semantics v one (fun g h =>
        ok g (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      have body := ok gate (List.mem_cons_self ..)
      change val v gate.y = value (pins v) (.bin p e f)
      rw [body, value, ← a, ← b]

theorem no_live (gs : List Gate) (live : List Nat)
    (absent : ∀ g ∈ gs, g.y.1 ∉ live) : cone gs live = [] := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [cone, if_neg (absent g (by simp))]
    exact ih (fun k h => absent k (by simp [h]))

theorem input_agreement (e : Wire) (x y : Val)
    (matchPins : ∀ i, i+2 < need e → x i = y i) : value x e = value y e := by
  induction e with
  | pin i => exact matchPins i (Nat.lt_succ_self _)
  | bit => rfl
  | inv a ih => exact congrArg (!·) (ih matchPins)
  | bin p a b ha hb =>
    rw [value, value, ha (fun i h => matchPins i (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))),
      hb (fun i h => matchPins i (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _)))]

theorem need_terminal (e : Wire) : 1 < need e := by
  induction e with
  | pin i => simp [need]
  | bit => exact Nat.lt_succ_self _
  | inv e h => exact h
  | bin p a b ha _ => exact Nat.lt_of_lt_of_le ha (Nat.le_max_left _ _)

def circuit (e : Wire) := lower (need e) e

theorem circuit_correct (e : Wire) : Correct (need e) e (circuit e) :=
  lower_correct _ _ (Nat.le_refl _)

-- Total extension: even inputs on which the output is false have a model
-- of the gate equations. No assumption about RTL satisfiability is needed.
theorem realize (e : Wire) (x : Val) :
    ∃ v, v 1 = true ∧ conforms v (circuit e).gates ∧
      val v (circuit e).out = value x e := by
  let init : Val := fun i => if i = 1 then true else x (i-2)
  let live := List.range (need e)
  have c := circuit_correct e
  have empty : cone (circuit e).gates live = [] := by
    apply no_live
    intro g h mem
    exact Nat.not_lt.mpr (c.scope g h).1 (List.mem_range.mp mem)
  obtain ⟨v, agree, all⟩ := extend_cone init _ live c.topo (by rw [empty]; simp [conforms])
  have one : v 1 = true := (agree 1 (List.mem_range.mpr (need_terminal e))).trans rfl
  refine ⟨v, one, all, (c.semantics v one all).trans ?_⟩
  apply input_agreement
  intro i hi
  unfold pins
  rw [agree _ (List.mem_range.mpr hi)]
  simp [init]

def observed (e : Wire) : List Lit :=
  (List.range (need e)).map (fun i => (i, false))

def query (rt : Bool) (e : Wire) : DB :=
  let net := circuit e
  encode rt (cone net.gates (roots [net.out] (observed e))) [net.out]

theorem rtl_cnf (rt : Bool) (e : Wire) :
    HasModel (query rt e) ↔ ∃ x, value x e = true := by
  have exactCNF := projected_cnf rt _ [(circuit e).out] (observed e) (circuit_correct e).topo
  constructor
  · intro model
    obtain ⟨v, one, goal, eq⟩ := exactCNF.mp model
    exact ⟨pins v, ((circuit_correct e).semantics v one eq).symm.trans
      (goal _ (by simp))⟩
  · rintro ⟨x, hit⟩
    obtain ⟨v, one, eq, out⟩ := realize e x
    exact exactCNF.mpr ⟨v, one, by simpa using out.trans hit, eq⟩

-- Every model of the projected query drives the emitted RTL violation.
theorem replay (rt : Bool) (e : Wire) (v : Val) (ok : sat v (query rt e)) :
    value (pins v) e = true := by
  let c := circuit e
  let live := roots [c.out] (observed e)
  have virt : valid v (cone c.gates live) [c.out] := (encode_exact ..).mp ok
  obtain ⟨u, agree, eq⟩ := extend_cone v c.gates live (circuit_correct e).topo virt.2.2
  have one := (agree 1 (by simp [live, roots])).trans virt.1
  have same : value (pins v) e = value (pins u) e := by
    apply input_agreement
    intro i hi
    have mem : (i+2, false) ∈ observed e := List.mem_map.mpr ⟨i+2, List.mem_range.mpr hi, rfl⟩
    have visible : i+2 ∈ live :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(i+2,false), List.mem_append_right _ mem, rfl⟩)
    exact (agree _ visible).symm
  rw [same, ← (circuit_correct e).semantics u one eq]
  have h : c.out.1 ∈ live := List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨c.out, List.mem_cons_self .., rfl⟩)
  change val u c.out = true
  unfold val
  rw [agree c.out.1 h]
  exact virt.2.1 _ (by simp)

-- The input language is two-state, with the condition evaluated before
-- choosing either arm. The source of both state updates is the old frame.
def disj (x y : Wire) : Wire := .inv (.bin false (.inv x) (.inv y))
def mux (s t f : Wire) : Wire := disj (.bin false s t) (.bin false (.inv s) f)

theorem disj_eval (v : Val) (a b : Wire) :
    value v (disj a b) = (value v a || value v b) := by
  simp only [disj, value, Bool.false_eq_true, if_false]
  cases value v a <;> cases value v b <;> decide

theorem mux_eval (v : Val) (s t f : Wire) :
    value v (mux s t f) = if value v s then value v t else value v f := by
  simp only [mux, disj_eval, value, Bool.false_eq_true, if_false]
  cases value v s <;> simp

def substitute (w : Nat → Wire) : Wire → Wire
  | .pin i => w i
  | .bit b => .bit b
  | .inv e => .inv (substitute w e)
  | .bin p a b => .bin p (substitute w a) (substitute w b)

theorem subst_eval (v : Val) (w : Nat → Wire) (e : Wire) :
    value v (substitute w e) = value (fun i => value v (w i)) e := by
  induction e with
  | pin | bit => rfl
  | inv _ ih => simp only [substitute, value, ih]
  | bin _ _ _ ha hb => simp only [substitute, value, ha, hb]

abbrev Bundle := Nat → Wire
def readBundle (v : Val) (w : Bundle) : Val := fun i => value v (w i)
def join {α : Type} (q x : Nat → α) (i : Nat) : α :=
  if i % 2 = 0 then q (i/2) else x (i/2)

theorem join_eval (v : Val) (q x : Bundle) :
    readBundle v (join q x) = join (readBundle v q) (readBundle v x) := by
  funext i
  unfold readBundle join
  split <;> rfl

structure Machine where
  next : Bundle
  outputs : List Wire

def mismatch (left right : List Wire) : Wire :=
  match left, right with
  | [], [] => .bit false
  | a :: as', b :: bs => disj (.bin true a b) (mismatch as' bs)
  | _, _ => .bit true

theorem mismatch_eval (v : Val) (a b : List Wire) :
    value v (mismatch a b) = false ↔ a.map (value v) = b.map (value v) := by
  induction a generalizing b with
  | nil => cases b <;> simp [mismatch, value]
  | cons x xs ih =>
    cases b with
    | nil => simp [mismatch, value]
    | cons y ys => simp [mismatch, disj_eval, value, ih]

def advance (m : Machine) (s : Bundle) : Bundle :=
  fun i => substitute s (m.next i)

def unroll (a b : Machine) (qa qb : Bundle) : List Bundle → Wire
  | [] => .bit false
  | x :: xs =>
    let l := join qa x
    let r := join qb x
    disj (mismatch (a.outputs.map (substitute l)) (b.outputs.map (substitute r)))
      (unroll a b (advance a l) (advance b r) xs)

-- Concrete trace on the same sampled input list, independent of the CNF.
def trace (m : Machine) (q : Val) : List Val → List (List Bool)
  | [] => []
  | x :: xs =>
    let env := join q x
    m.outputs.map (value env) :: trace m (fun i => value env (m.next i)) xs

theorem advance_eval (v : Val) (m : Machine) (s : Bundle) :
    readBundle v (advance m s) = fun i => value (readBundle v s) (m.next i) := by
  funext i
  exact subst_eval v s (m.next i)

theorem outputs_eval (v : Val) (s : Bundle) (out : List Wire) :
    (out.map (substitute s)).map (value v) = out.map (value (readBundle v s)) := by
  simp only [List.map_map, Function.comp_def, subst_eval, readBundle]
  rfl

theorem unroll_exact (v : Val) (a b : Machine) (qa qb : Bundle) (xs : List Bundle) :
    value v (unroll a b qa qb xs) = false ↔
    trace a (readBundle v qa) (xs.map (readBundle v)) =
    trace b (readBundle v qb) (xs.map (readBundle v)) := by
  induction xs generalizing qa qb with
  | nil => simp [unroll, value, trace]
  | cons x xs ih =>
    simp only [unroll, disj_eval, Bool.or_eq_false_iff, mismatch_eval, outputs_eval, ih,
      advance_eval, join_eval, List.map_cons, trace, List.cons.injEq]

def SameTrace (v : Val) (a b : Machine) (qa qb : Bundle) (xs : List Bundle) : Prop :=
  trace a (readBundle v qa) (xs.map (readBundle v)) =
  trace b (readBundle v qb) (xs.map (readBundle v))

def violation (guard : Wire) (a b : Machine) (qa qb : Bundle) (xs : List Bundle) :=
  Wire.bin false guard (unroll a b qa qb xs)

theorem violation_exact (v : Val) (guard : Wire) (a b : Machine)
    (qa qb : Bundle) (xs : List Bundle) :
    value v (violation guard a b qa qb xs) = true ↔
      value v guard = true ∧ ¬SameTrace v a b qa qb xs := by
  unfold SameTrace
  rw [← unroll_exact]
  simp [violation, value]

-- The decision is only about the supplied finite window. A satisfiable
-- input domain must be checked separately before reporting equivalence.
theorem bounded_exact (rt : Bool) (guard : Wire) (a b : Machine)
    (qa qb : Bundle) (xs : List Bundle) :
    search (query rt (violation guard a b qa qb xs)) = .unsat ↔
      ∀ v, value v guard = true → SameTrace v a b qa qb xs := by
  rw [search_exact, rtl_cnf]
  simp only [violation_exact, not_exists, not_and, Classical.not_not]

theorem bounded_witness (rt : Bool) (guard : Wire) (a b : Machine)
    (qa qb : Bundle) (xs : List Bundle) (v : Val)
    (found : search (query rt (violation guard a b qa qb xs)) = .model v) :
    value (pins v) guard = true ∧ ¬SameTrace (pins v) a b qa qb xs := by
  apply (violation_exact ..).mp
  apply replay rt
  have sound := solve_sound (mass (query rt (violation guard a b qa qb xs)))
    (query rt (violation guard a b qa qb xs))
  unfold search at found
  rw [found] at sound
  exact sound

theorem bounded_decided (rt : Bool) (guard : Wire) (a b : Machine)
    (qa qb : Bundle) (xs : List Bundle) :
    search (query rt (violation guard a b qa qb xs)) ≠ .unknown :=
  solve_complete _ _ (Nat.le_refl _)

-- A checked reply can come from any producer. This theorem makes no
-- correctness assumption about its branch order or heuristics.
theorem checked_trace (rt : Bool) (guard : Wire) (a b : Machine)
    (qa qb : Bundle) (xs : List Bundle) (fuel : Nat) (reply : Sum Row DB)
    (ok : accepts rt (circuit (violation guard a b qa qb xs)).gates
      [(circuit (violation guard a b qa qb xs)).out]
      (observed (violation guard a b qa qb xs)) fuel reply = true) :
    (∃ v, value v guard = true ∧ ¬SameTrace v a b qa qb xs) ↔ reply.isLeft = true := by
  let e := violation guard a b qa qb xs
  have topo := (circuit_correct e).topo
  have cert := accepted_result rt _ [(circuit e).out] (observed e) topo fuel reply ok
  have rel := projected_cnf rt _ [(circuit e).out] (observed e) topo
  have h : HasModel (query rt e) ↔ reply.isLeft = true := rel.trans cert
  rw [rtl_cnf] at h
  simpa only [e, violation_exact] using h

-- Conflict-driven search: semantic invariants of the transition rules.
-- Decisions and temporary assumptions are explicitly separated from units.
def agrees (v : Val) (xs : Row) := ∀ l ∈ xs, val v l = true
def denied (xs : Row) (c : Row) := ∀ l ∈ c, neg l ∈ xs

theorem denied_false {v : Val} {xs c : Row} (a : agrees v xs) (d : denied xs c) :
    c.any (val v) = false := by
  cases h : c.any (val v) with
  | false => rfl
  | true =>
    obtain ⟨l, mem, ht⟩ := List.any_eq_true.mp h
    have contra := a _ (d l mem)
    simp [neg_val, ht] at contra

-- A blocker can be stale as a watch, but must still be in this clause.
theorem blocker_true {v : Val} {xs c : Row} {l : Lit}
    (a : agrees v xs) (live : l ∈ c) (set : l ∈ xs) : c.any (val v) = true :=
  List.any_eq_true.mpr ⟨l, live, a _ set⟩

-- A swap of either watch with a replacement in the remaining row only
-- changes the order. The implementation still owes bucket ownership.
theorem watch_swap (v : Val) (keep dead k : Lit) (before after : Row) :
    (keep :: dead :: (before ++ k :: after)).any (val v) =
    (keep :: k :: (before ++ dead :: after)).any (val v) := by
  simp only [List.any_cons, List.any_append]
  cases val v keep <;> cases val v dead <;> cases val v k <;>
    cases before.any (val v) <;> simp

theorem watch_unit {v : Val} {xs tail : Row} {keep dead : Lit}
    (a : agrees v xs) (fired : neg dead ∈ xs)
    (noReplacement : denied xs tail)
    (satisfied : (keep :: dead :: tail).any (val v) = true) :
    val v keep = true := by
  have d : denied xs (dead :: tail) := by
    intro l mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact fired
    · exact noReplacement l rest
  rw [List.any_cons, denied_false a d, Bool.or_false] at satisfied
  exact satisfied

-- A derivation may use arbitrarily many resolution pivots. Reordering and
-- removing duplicates preserve membership. Strengthening requires a proof.
inductive Learned (f : DB) : Row → Prop where
  | premise {c} (hc : c ∈ f) : Learned f c
  | rup {c} (proof : RUP f c) : Learned f c
  | rearrange {c d} (hc : Learned f c) (sub : ∀ l ∈ c, l ∈ d) : Learned f d
  | resolve {l c d} (left : Learned f (l :: c)) (right : Learned f (neg l :: d)) :
      Learned f (c ++ d)

theorem learned_true {f : DB} {v : Val} {c : Row}
    (proof : Learned f c) (h : sat v f) : c.any (val v) = true := by
  induction proof with
  | premise mem => exact h _ mem
  | rup p => exact rup_sound p h
  | rearrange _ sub ih =>
    obtain ⟨l, mem, yes⟩ := List.any_eq_true.mp ih
    exact List.any_eq_true.mpr ⟨l, sub l mem, yes⟩
  | @resolve l c d _ _ hl hr =>
    cases hlit : val v l
    · have hit : c.any (val v) = true := by simpa [hlit] using hl
      simp [List.any_append, hit]
    · have hit : d.any (val v) = true := by simpa [neg_val, hlit] using hr
      simp [List.any_append, hit]

-- Checkpoints have to be reachable under the same base. This prevents
-- retaining a conditional unit as a permanent fact after a backjump.
inductive Reach (base : DB) : DB → Row → Row → Prop where
  | start : Reach base base [] []
  | decide {f ds t} (prev : Reach base f ds t) (l : Lit) :
      Reach base f (l :: ds) (l :: t)
  | record {f ds t l rest} (prev : Reach base f ds t)
      (reason : Learned f (l :: rest)) (others : denied t rest) :
      Reach base f ds (l :: t)
  | learn {f ds t c} (prev : Reach base f ds t) (proof : Learned f c) :
      Reach base (c :: f) ds t
  | shrink {f ds t} {g : DB} (prev : Reach base f ds t) (retained : ∀ c ∈ g, c ∈ f) :
      Reach base g ds t
  | rewind {f ds t old ds' t'} (prev : Reach base f ds t)
      (checkpoint : Reach base old ds' t') : Reach base f ds' t'

theorem reach_sound {base f : DB} {ds t : Row} (r : Reach base f ds t)
    (v : Val) (model : sat v base) :
    sat v f ∧ (agrees v ds → agrees v t) := by
  induction r with
  | start => exact ⟨model, id⟩
  | decide _ l ih =>
    refine ⟨ih.1, ?_⟩
    intro a k mem
    rcases List.mem_cons.mp mem with eq | old
    · exact a k (List.mem_cons.mpr (.inl eq))
    · exact ih.2 (fun i hi => a i (List.mem_cons_of_mem _ hi)) k old
  | record _ reason missed ih =>
    refine ⟨ih.1, ?_⟩
    intro a k mem
    rcases List.mem_cons.mp mem with rfl | old
    · have hit := learned_true reason ih.1
      simpa only [List.any_cons, denied_false (ih.2 a) missed, Bool.or_false] using hit
    · exact ih.2 a k old
  | learn _ proof ih => exact ⟨(sat_cons ..).mpr ⟨learned_true proof ih.1, ih.1⟩, ih.2⟩
  | shrink _ sub ih => exact ⟨fun c hc => ih.1 c (sub c hc), ih.2⟩
  | rewind _ _ current old => exact ⟨current.1, old.2⟩

theorem conflict_sound {base f : DB} {ds t c : Row} (r : Reach base f ds t)
    (reason : Learned f c) (conflict : denied t c) :
    ¬∃ v, sat v base ∧ agrees v ds := by
  rintro ⟨v, hv, hd⟩
  obtain ⟨current, trail⟩ := reach_sound r v hv
  have h := learned_true reason current
  rw [denied_false (trail hd) conflict] at h
  contradiction

theorem root_conflict {base f : DB} {t c : Row} (r : Reach base f [] t)
    (reason : Learned f c) (conflict : denied t c) : ¬HasModel base := by
  rintro ⟨v, hv⟩
  exact conflict_sound r reason conflict ⟨v, hv, by simp [agrees]⟩

theorem rtl_root_conflict {rt : Bool} {guard : Wire} {a b : Machine}
    {qa qb : Bundle} {xs : List Bundle} {f : DB} {t c : Row}
    (run : Reach (query rt (violation guard a b qa qb xs)) f [] t)
    (reason : Learned f c) (conflict : denied t c) :
    ∀ v, value v guard = true → SameTrace v a b qa qb xs :=
  (bounded_exact ..).mp ((search_exact _).mpr (root_conflict run reason conflict))

-- Final labels carry different obligations. No empty-domain or zero-frame
-- query is promoted to a proof of a nonempty comparison.
inductive Decision where
  | inconsistent
  | bounded
  | different (input : Val)
  | unknown

def judge (rt : Bool) (guard : Wire) (a b : Machine)
    (qa qb : Bundle) (xs : List Bundle) : Decision :=
  if xs.isEmpty || a.outputs.isEmpty || a.outputs.length != b.outputs.length then .unknown
  else
    match search (query rt guard) with
    | .unsat => .inconsistent
    | .unknown => .unknown
    | .model _ =>
      match search (query rt (violation guard a b qa qb xs)) with
      | .model v => .different (pins v)
      | .unsat => .bounded
      | .unknown => .unknown

def Admissible (a b : Machine) (xs : List Bundle) :=
  (xs.isEmpty || a.outputs.isEmpty || a.outputs.length != b.outputs.length) = false

def verdictSpec (guard : Wire) (a b : Machine) (qa qb : Bundle)
    (xs : List Bundle) : Decision → Prop
  | .unknown => ¬Admissible a b xs
  | .inconsistent => Admissible a b xs ∧ ¬∃ v, value v guard = true
  | .bounded => Admissible a b xs ∧ (∃ v, value v guard = true) ∧
      ∀ v, value v guard = true → SameTrace v a b qa qb xs
  | .different v => Admissible a b xs ∧ value v guard = true ∧
      ¬SameTrace v a b qa qb xs

theorem final_decision (rt : Bool) (guard : Wire) (a b : Machine)
    (qa qb : Bundle) (xs : List Bundle) :
    verdictSpec guard a b qa qb xs (judge rt guard a b qa qb xs) := by
  unfold judge
  split
  next bad =>
    change ¬Admissible a b xs
    simp [Admissible, bad]
  next good =>
    have admissible : Admissible a b xs := Bool.eq_false_iff.mpr good
    cases domain : search (query rt guard) with
    | unknown => exact False.elim (solve_complete _ _ (Nat.le_refl _) domain)
    | unsat =>
      exact ⟨admissible, fun h => (search_exact _).mp domain ((rtl_cnf _ _).mpr h)⟩
    | model witness =>
      have satGuard := solve_sound (mass (query rt guard)) (query rt guard)
      unfold search at domain
      rw [domain] at satGuard
      have hit := replay rt guard witness satGuard
      cases h : search (query rt (violation guard a b qa qb xs)) with
      | unknown => exact False.elim (bounded_decided rt guard a b qa qb xs h)
      | unsat => exact ⟨admissible, ⟨_, hit⟩, (bounded_exact ..).mp h⟩
      | model v => exact ⟨admissible, bounded_witness rt guard a b qa qb xs v h⟩

-- Executable boundary examples. One bit of state captures input zero.
private def flop : Machine := ⟨fun _ => .pin 1, [.pin 0]⟩
private def zero : Machine := ⟨fun _ => .bit false, [.pin 0]⟩
private def reset : Bundle := fun _ => .bit false
private def sample (n : Nat) : Bundle := fun _ => .pin n

example : solve 0 [[(2,false)]] = .unknown := by rfl
example : search [[(2,false)],[(2,true)]] = .unsat := by rfl
example : judge true (.bit false) flop flop reset reset [sample 0] = .inconsistent := by rfl
example : judge false (.bit true) flop zero reset reset [] = .unknown := by rfl
example : judge false (.bit true) flop zero reset reset [sample 0] = .bounded := by rfl
example : (match judge true (.bit true) flop zero reset reset [sample 0, sample 1] with
    | .different v => v 0 | _ => false) = true := by rfl

#print axioms sat_cons
#print axioms assigned_true
#print axioms setLit_id
#print axioms filter_exact
#print axioms residual_exact
#print axioms take_branch
#print axioms unit_exact
#print axioms branch_exact
#print axioms unit_mem
#print axioms mass_cons
#print axioms mass_le
#print axioms mass_unit
#print axioms mass_branch
#print axioms lift_sound
#print axioms solve_sound
#print axioms solve_complete
#print axioms search_exact
#print axioms earlier_fresh
#print axioms ordered_append
#print axioms lower_correct
#print axioms no_live
#print axioms input_agreement
#print axioms need_terminal
#print axioms circuit_correct
#print axioms realize
#print axioms rtl_cnf
#print axioms replay
#print axioms disj_eval
#print axioms mux_eval
#print axioms subst_eval
#print axioms join_eval
#print axioms mismatch_eval
#print axioms advance_eval
#print axioms outputs_eval
#print axioms unroll_exact
#print axioms violation_exact
#print axioms bounded_exact
#print axioms bounded_witness
#print axioms bounded_decided
#print axioms checked_trace
#print axioms denied_false
#print axioms blocker_true
#print axioms watch_swap
#print axioms watch_unit
#print axioms learned_true
#print axioms reach_sound
#print axioms conflict_sound
#print axioms root_conflict
#print axioms rtl_root_conflict
#print axioms final_decision
end DecisionChain
