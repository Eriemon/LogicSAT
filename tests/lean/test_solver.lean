import Lean

/-! Build from the project root. Read the three production files at elaboration time.
The parser below accepts only the clause-template language and the u64 masks.
Lean checks the resulting data, not the Rust/Rattle compiler or the parser. -/
namespace Solver
open Lean Elab Term

private def between (src start stop : String) : Except String String := do
  let [_, rest] := src.splitOn start | throw s!"expected one marker {start}"
  let part :: _ :: _ := rest.splitOn stop | throw s!"missing terminator {stop}"
  return part

-- Tags for signed gate pins. No solver variable number is reused here.
private def pin : String → Except String Nat
  | "a" => .ok 0
  | "-a" => .ok 1
  | "b" => .ok 2
  | "-b" => .ok 3
  | "y" => .ok 4
  | "-y" => .ok 5
  | s => .error s!"unexpected literal {s}"

private def rows (src op : String) : Except String (List (List Nat)) := do
  let body ← between src "pub(crate) fn emit_cnf(" "    // Compile the exact fan-in"
  let arm ← between body ("Op::" ++ op ++ "(a, b) => {") "}"
  let lines := (arm.splitOn "\n").map String.trim |>.filter (· != "")
  unless lines.getLast? == some "(a, b)" do throw "gate must return both dependencies"
  lines.dropLast.mapM fun line => do
    unless line.startsWith "emit(&[" && line.endsWith "]);" do
      throw s!"unexpected statement {line}"
    ((line.drop 7 |>.dropRight 3).splitOn ",").mapM (fun t => pin t.trim)

private def masks (src : String) : Except String (List Nat) := do
  let body ← between src "const LANES: [u64; 6] = [" "];"
  let words := (body.splitOn ",").map String.trim |>.filter (· != "")
  unless words.length == 6 do throw "expected six masks"
  words.mapM fun word => do
    unless word.startsWith "0x" && word.length == 18 do throw "invalid mask length"
    (word.drop 2).toList.foldlM (fun n c => do
      let some digit := "0123456789abcdef".toList.idxOf? c | throw "invalid hex digit"
      pure (16*n + digit)) 0

elab "gateRows% " file:str op:str : term => do
  let src ← IO.FS.readFile file.getString
  match rows src op.getString with
  | .ok data => return toExpr data
  | .error e => throwError "{e}"

elab "laneMasks% " file:str : term => do
  let src ← IO.FS.readFile file.getString
  match masks src with
  | .ok data => return toExpr data
  | .error e => throwError "{e}"

def rustAnd := gateRows% "rust/src/logic.rs" "And"
def rustXor := gateRows% "rust/src/logic.rs" "Parity"
def rtAnd := gateRows% "rattle/src/general/logic.rt" "And"
def rtXor := gateRows% "rattle/src/general/logic.rt" "Parity"
def lanes := laneMasks% "rattle/src/logic.rt"

def pinValue (a b y : Bool) : Nat → Bool
  | 0 => a
  | 1 => !a
  | 2 => b
  | 3 => !b
  | 4 => y
  | _ => !y

def holdsRows (rs : List (List Nat)) (a b y : Bool) : Bool :=
  rs.all (fun row => row.any (pinValue a b y))

theorem same_templates : rustAnd = rtAnd ∧ rustXor = rtXor := by decide

theorem and_correct (a b y : Bool) :
    holdsRows rustAnd a b y = true ↔ y = (a && b) := by
  cases a <;> cases b <;> cases y <;> decide

theorem xor_correct (a b y : Bool) :
    holdsRows rustXor a b y = true ↔ y = (a != b) := by
  cases a <;> cases b <;> cases y <;> decide

-- Compare all 384 bits with the binary digits of their assignment numbers.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem lane_layout : ∀ i : Fin 6, ∀ j : Fin 64,
    (lanes[i.val]!).testBit j.val = j.val.testBit i.val := by decide +kernel


abbrev Val := Nat → Bool
abbrev Lit := Nat × Bool
abbrev Row := List Lit
abbrev DB := List Row

def neg (l : Lit) : Lit := (l.1, !l.2)
def val (v : Val) (l : Lit) : Bool := v l.1 != l.2
def sat (v : Val) (f : DB) : Prop := ∀ c ∈ f, c.any (val v) = true

theorem neg_val (v : Val) (l : Lit) : val v (neg l) = !(val v l) := by
  simp only [neg, val]
  cases v l.1 <;> cases l.2 <;> decide

structure Gate where
  parity : Bool
  a : Lit
  b : Lit
  y : Lit

def plug (g : Gate) : Nat → Lit
  | 0 => g.a
  | 1 => neg g.a
  | 2 => g.b
  | 3 => neg g.b
  | 4 => g.y
  | _ => neg g.y

def rowsFor (rt parity : Bool) : List (List Nat) :=
  if rt then (if parity then rtXor else rtAnd)
  else (if parity then rustXor else rustAnd)

def emit (rt : Bool) (g : Gate) : DB :=
  (rowsFor rt g.parity).map (fun row => row.map (plug g))

def equation (v : Val) (g : Gate) : Prop :=
  val v g.y = if g.parity then val v g.a != val v g.b else val v g.a && val v g.b

theorem plug_val (g : Gate) (v : Val) (n : Nat) :
    val v (plug g n) = pinValue (val v g.a) (val v g.b) (val v g.y) n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp [plug, pinValue, neg_val]

theorem gate_exact (rt : Bool) (v : Val) (g : Gate) : sat v (emit rt g) ↔ equation v g := by
  have h : sat v (emit rt g) ↔
      holdsRows (rowsFor rt g.parity) (val v g.a) (val v g.b) (val v g.y) = true := by
    simp only [sat, emit, holdsRows, List.forall_mem_map, List.any_map, Function.comp_def,
      List.all_eq_true, plug_val]
  rw [h]
  unfold equation rowsFor
  rw [← same_templates.1, ← same_templates.2]
  cases rt <;> cases g.parity <;> simp [xor_correct, and_correct]

-- The list is the emitted cone, not every gate allocated by the frontend.
def encode (rt : Bool) (gates : List Gate) (goals : List Lit) : DB :=
  [[(1, false)]] ++ goals.map (fun l => [l]) ++ gates.flatMap (emit rt)

def valid (v : Val) (gates : List Gate) (goals : List Lit) : Prop :=
  v 1 = true ∧ (∀ l ∈ goals, val v l = true) ∧ ∀ g ∈ gates, equation v g

theorem encode_exact (rt : Bool) (gs : List Gate) (goals : List Lit) (v : Val) :
    sat v (encode rt gs goals) ↔ valid v gs goals := by
  have append (xs ys : DB) : sat v (xs ++ ys) ↔ sat v xs ∧ sat v ys := by
    simp [sat, or_imp, forall_and]
  have gates : sat v (gs.flatMap (emit rt)) ↔ ∀ g ∈ gs, equation v g := by
    induction gs with
    | nil => simp [sat]
    | cons g gs ih => simp [append, gate_exact, ih]
  simp only [encode, append, gates, valid, and_assoc]
  have unit : sat v [[(1, false)]] ↔ v 1 = true := by simp [sat, val]
  have target : sat v (goals.map fun l => [l]) ↔ ∀ l ∈ goals, val v l = true := by
    simp only [sat, List.forall_mem_map, List.any_cons, List.any_nil, Bool.or_false]
  rw [unit, target]

-- A unit reason is a live clause whose other literals are already refuted.
-- Temporary assumptions are the complements of the proposed clause.
inductive Forced (f : DB) (c : Row) : Lit → Prop where
  | assumeNeg {l} (mem : l ∈ c) : Forced f c (neg l)
  | unit {l row} (live : row ∈ f) (mem : l ∈ row)
      (others : ∀ k ∈ row, k ≠ l → Forced f c (neg k)) : Forced f c l

def RUP (f : DB) (c : Row) : Prop :=
  ∃ row ∈ f, ∀ l ∈ row, Forced f c (neg l)

theorem forced_true {f : DB} {v : Val} {c : Row} (hv : sat v f)
    (hc : c.any (val v) = false) {l : Lit} (proof : Forced f c l) : val v l = true := by
  induction proof with
  | @assumeNeg x mem =>
    rw [neg_val]
    cases hx : val v x with
    | false => rfl
    | true =>
      have hit : c.any (val v) = true := List.any_eq_true.mpr ⟨x, mem, hx⟩
      simp [hc] at hit
  | @unit l row live _ _ ih =>
    obtain ⟨k, hk, htrue⟩ := List.any_eq_true.mp (hv row live)
    by_cases h : k = l
    · exact h ▸ htrue
    · have hfalse := ih k hk h
      simp [neg_val, htrue] at hfalse

theorem rup_sound {f : DB} {c : Row} (proof : RUP f c) {v : Val} (hv : sat v f) :
    c.any (val v) = true := by
  cases hc : c.any (val v) with
  | true => rfl
  | false =>
    obtain ⟨row, live, denied⟩ := proof
    obtain ⟨l, mem, ht⟩ := List.any_eq_true.mp (hv row live)
    have bad := forced_true hv hc (denied l mem)
    simp [neg_val, ht] at bad

-- Requiring live reasons after deletion prevents use of obsolete units.
inductive Closed : DB → Prop where
  | finish {f} (proof : RUP f []) : Closed f
  | learn {f c} (proof : RUP f c) (rest : Closed (c :: f)) : Closed f
  | weaken {f g : DB} (sub : ∀ c ∈ g, c ∈ f) (rest : Closed g) : Closed f

theorem closed_unsat {f : DB} (trace : Closed f) (v : Val) : ¬sat v f := by
  induction trace with
  | finish proof =>
    intro hv
    have impossible := rup_sound proof hv
    simp at impossible
  | learn proof _ ih =>
    intro hv
    apply ih
    intro row hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact rup_sound proof hv
    · exact hv row h
  | weaken sub _ ih => exact fun hv => ih (fun c h => hv c (sub c h))

theorem model_sound (rt : Bool) (gs : List Gate) (goals : List Lit) (v : Val)
    (accepted : sat v (encode rt gs goals)) : valid v gs goals :=
  (encode_exact rt gs goals v).mp accepted

theorem refutation_sound (rt : Bool) (gs : List Gate) (goals : List Lit)
    (trace : Closed (encode rt gs goals)) : ¬∃ v, valid v gs goals := by
  rintro ⟨v, hv⟩
  exact closed_unsat trace v ((encode_exact rt gs goals v).mpr hv)

-- Reverse-topological reachability. Nodes at a cut have no defining gate
-- in this list. Projected variables are roots but are not asserted true.
def cone : List Gate → List Nat → List Gate
  | [], _ => []
  | g :: gs, live =>
    if g.y.1 ∈ live then g :: cone gs (g.a.1 :: g.b.1 :: live) else cone gs live

def roots (goals project : List Lit) : List Nat :=
  1 :: (goals ++ project).map Prod.fst

def agreeOn (u v : Val) (live : List Nat) : Prop := ∀ i ∈ live, u i = v i
def conforms (v : Val) (gs : List Gate) : Prop := ∀ g ∈ gs, equation v g

-- Earlier entries in the list may use later outputs, never the converse.
def freshFor (i : Nat) (g : Gate) : Prop := g.a.1 ≠ i ∧ g.b.1 ≠ i ∧ g.y.1 ≠ i
def ordered : List Gate → Prop
  | [] => True
  | g :: gs => g.a.1 ≠ g.y.1 ∧ g.b.1 ≠ g.y.1 ∧
      (∀ h ∈ gs, freshFor g.y.1 h) ∧ ordered gs

theorem restrict_cone (v : Val) (gs : List Gate) (live : List Nat)
    (all : conforms v gs) : conforms v (cone gs live) := by
  induction gs generalizing live with
  | nil => exact all
  | cons g gs ih =>
    have tail : conforms v gs := fun h mem => all h (by simp [mem])
    rw [cone]
    split
    · intro h mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact all h (by simp)
      · exact ih _ tail h rest
    · exact ih _ tail

def assign (v : Val) (i : Nat) (x : Bool) : Val := fun j => if j = i then x else v j

theorem unaffected (u : Val) (i : Nat) (x : Bool) (h : Gate)
    (safe : freshFor i h) (eq : equation u h) : equation (assign u i x) h := by
  simp only [equation, val, assign, if_neg safe.1, if_neg safe.2.1, if_neg safe.2.2] at *
  exact eq

theorem extend_cone (v : Val) (gs : List Gate) (live : List Nat) (topo : ordered gs)
    (ok : conforms v (cone gs live)) : ∃ u, agreeOn u v live ∧ conforms u gs := by
  induction gs generalizing live with
  | nil => exact ⟨v, fun _ _ => rfl, ok⟩
  | cons g gs ih =>
    obtain ⟨ha, hb, safe, rest⟩ := topo
    rw [cone] at ok
    split at ok
    next active =>
      obtain ⟨u, agree, full⟩ := ih _ rest (fun h m => ok h (List.mem_cons_of_mem _ m))
      have eq := ok g (by simp)
      refine ⟨u, fun i m => agree i (by simp [m]), ?_⟩
      intro h m
      rcases List.mem_cons.mp m with rfl | hm
      · simp only [equation, val, agree h.a.1 (by simp), agree h.b.1 (by simp),
          agree h.y.1 (by simp [active])]
        exact eq
      · exact full h hm
    next inactive =>
      obtain ⟨u, agree, full⟩ := ih live rest ok
      let x := if g.parity then val u g.a != val u g.b else val u g.a && val u g.b
      refine ⟨assign u g.y.1 (x != g.y.2), ?_, ?_⟩
      · intro i m
        have ne : i ≠ g.y.1 := fun e => inactive (e ▸ m)
        simp [assign, ne, agree i m]
      · intro h m
        rcases List.mem_cons.mp m with rfl | hm
        · simp only [equation, val, assign, if_pos rfl, if_neg ha, if_neg hb]
          change ((x != h.y.2) != h.y.2) = x
          cases x <;> cases h.y.2 <;> decide
        · exact unaffected u _ _ h (safe h hm) (full h hm)

theorem projected_cnf (rt : Bool) (gs : List Gate) (goals project : List Lit)
    (topo : ordered gs) :
    (∃ v, sat v (encode rt (cone gs (roots goals project)) goals)) ↔
    ∃ u, valid u gs goals := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨one, requested, ok⟩ := (encode_exact _ _ _ _).mp hv
    obtain ⟨u, agree, full⟩ := extend_cone v gs (roots goals project) topo ok
    refine ⟨u, (agree 1 (by simp [roots])).trans one, ?_, full⟩
    intro l mem
    have h : l.1 ∈ roots goals project :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, List.mem_append_left _ mem, rfl⟩)
    simp only [val, agree l.1 h]
    exact requested l mem
  · rintro ⟨u, one, requested, full⟩
    exact ⟨u, (encode_exact _ _ _ _).mpr ⟨one, requested, restrict_cone u gs _ full⟩⟩

-- Small independent replay checker. A round extends the previous set with all
-- unit consequences. Running out of rounds means rejection, never acceptance.
def unitFrom (f : DB) (known : Row) (l : Lit) : Bool :=
  f.any fun row => decide (l ∈ row) &&
    row.all (fun k => decide (k = l) || decide (neg k ∈ known))

def propagate (f : DB) (c : Row) : Nat → Row
  | 0 => c.map neg
  | n+1 =>
    let known := propagate f c n
    known ++ f.flatten.filter (unitFrom f known)

theorem propagate_sound (f : DB) (c : Row) (n : Nat) :
    ∀ l ∈ propagate f c n, Forced f c l := by
  induction n with
  | zero =>
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
    exact Forced.assumeNeg hk
  | succ n ih =>
    intro l hl
    rcases List.mem_append.mp hl with old | new
    · exact ih l old
    obtain ⟨row, live, ok⟩ := List.any_eq_true.mp (List.mem_filter.mp new).2
    have both := Bool.and_eq_true_iff.mp ok
    refine Forced.unit live (of_decide_eq_true both.1) ?_
    intro k hk ne
    have hk' := List.all_eq_true.mp both.2 k hk
    simp only [ne, decide_false, Bool.false_or, decide_eq_true_eq] at hk'
    exact ih _ hk'

def checkRup (f : DB) (c : Row) (fuel : Nat) : Bool :=
  let known := propagate f c fuel
  f.any (fun row => row.all (fun l => decide (neg l ∈ known)))

theorem checkRup_sound (f : DB) (c : Row) (fuel : Nat)
    (ok : checkRup f c fuel = true) : RUP f c := by
  obtain ⟨row, live, all⟩ := List.any_eq_true.mp ok
  exact ⟨row, live, fun l h =>
    propagate_sound f c fuel _ (of_decide_eq_true (List.all_eq_true.mp all l h))⟩

def checkTrace (fuel : Nat) (f : DB) : List Row → Bool
  | [] => false
  | c :: cs =>
    checkRup f c fuel && (if c.isEmpty then cs.isEmpty else checkTrace fuel (c :: f) cs)

theorem checkTrace_sound (n : Nat) (f : DB) (trace : List Row)
    (ok : checkTrace n f trace = true) : Closed f := by
  induction trace generalizing f with
  | nil => simp [checkTrace] at ok
  | cons c cs ih =>
    rw [checkTrace] at ok
    obtain ⟨h, rest⟩ := Bool.and_eq_true_iff.mp ok
    have proof := checkRup_sound f c n h
    cases c with
    | nil => exact Closed.finish proof
    | cons a tail => exact Closed.learn proof (ih _ rest)

theorem accepted_unsat (n : Nat) (f : DB) (trace : List Row)
    (ok : checkTrace n f trace = true) : ¬∃ v, sat v f := by
  rintro ⟨v, hv⟩
  exact closed_unsat (checkTrace_sound n f trace ok) v hv

def checkModel (f : DB) (m : Row) : Bool :=
  f.all (fun row => row.any (val (fun i => decide ((i, false) ∈ m))))

theorem accepted_sat (f : DB) (m : Row) (ok : checkModel f m = true) : ∃ v, sat v f :=
  ⟨fun i => decide ((i, false) ∈ m), List.all_eq_true.mp ok⟩

-- Compose both executable checks with reverse cone selection and the
-- extracted gate tables. The frontend still owes the ordered graph.
def accepts (rt : Bool) (gs : List Gate) (goals project : List Lit)
    (fuel : Nat) (reply : Sum Row DB) : Bool :=
  let f := encode rt (cone gs (roots goals project)) goals
  match reply with
  | .inl model => checkModel f model
  | .inr trace => checkTrace fuel f trace

theorem accepted_result (rt : Bool) (gs : List Gate) (goals project : List Lit)
    (topo : ordered gs) (fuel : Nat) (reply : Sum Row DB)
    (ok : accepts rt gs goals project fuel reply = true) :
    (∃ u, valid u gs goals) ↔ reply.isLeft = true := by
  have projection := projected_cnf rt gs goals project topo
  cases reply with
  | inl model =>
    exact ⟨fun _ => rfl, fun _ => projection.mp (accepted_sat _ model ok)⟩
  | inr trace =>
    constructor
    · intro validGraph
      exact False.elim (accepted_unsat fuel _ trace ok (projection.mpr validGraph))
    · intro h
      contradiction

-- Execute on a strict, line-oriented subset of the CLI streams. The I/O and
-- text decoding boundary is outside the theorems on parsed rows above.
def tokens (line : String) : List String :=
  ((line.replace "\t" " ").trim.splitOn " ").filter (· != "")

def parseRow (n : Nat) (xs : List String) : Except String Row := do
  unless xs.getLast? == some "0" do throw "unterminated row"
  xs.dropLast.mapM fun x => do
    let some z := x.toInt? | throw "expected a signed integer"
    unless 0 < z.natAbs && z.natAbs ≤ n do throw "variable out of range"
    return (z.natAbs, decide (z < 0))

def verifyOutput (cnf reply : String) : Except String Bool := do
  let lines := fun (s : String) => ((s.splitOn "\n").map tokens).filter (!·.isEmpty)
  let ["p", "cnf", vars, count] :: body := lines cnf | throw "missing header"
  let some n := vars.toNat? | throw "bad variable count"
  unless count.toNat? == some body.length do throw "bad clause count"
  let f ← body.mapM (parseRow n)
  match lines reply with
  | [["s", "SATISFIABLE"], "v" :: lits] =>
    let m ← parseRow n lits
    unless m.length == n && (m.map Prod.fst).eraseDups.length == n do
      throw "expected a complete assignment"
    return checkModel f m
  | ["c", "UNSATISFIABLE"] :: proof =>
    return checkTrace (n+1) f (← proof.mapM (parseRow n))
  | _ => throw "unsupported reply"


#print axioms same_templates
#print axioms and_correct
#print axioms xor_correct
#print axioms lane_layout
#print axioms neg_val
#print axioms plug_val
#print axioms gate_exact
#print axioms encode_exact
#print axioms forced_true
#print axioms rup_sound
#print axioms closed_unsat
#print axioms model_sound
#print axioms refutation_sound
#print axioms restrict_cone
#print axioms unaffected
#print axioms extend_cone
#print axioms projected_cnf
#print axioms propagate_sound
#print axioms checkRup_sound
#print axioms checkTrace_sound
#print axioms accepted_unsat
#print axioms accepted_sat
#print axioms accepted_result

end Solver

def main (args : List String) : IO UInt32 := do
  if args.isEmpty || args.length % 2 != 0 then
    IO.eprintln "expected one or more FORMULA REPLY pairs"
    return 2
  let mut formula := ""
  let mut expectingFormula := true
  let mut status : UInt32 := 0
  for path in args do
    if expectingFormula then
      formula ← IO.FS.readFile path
    else
      match Solver.verifyOutput formula (← IO.FS.readFile path) with
      | .ok true => IO.println s!"ACCEPTED {path}"
      | .ok false =>
        IO.println s!"REJECTED {path}"
        if status == 0 then status := 1
      | .error e =>
        IO.eprintln s!"{path}: {e}"
        status := 2
    expectingFormula := !expectingFormula
  return status
