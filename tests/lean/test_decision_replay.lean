import tests.lean.test_decision_chain

/-! An executable cross-check. Run with a new output directory and the two
binaries supplied through the environment. All commands are local. -/
namespace DecisionReplay
open Solver DecisionChain

def ensure (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

def required (key : String) : IO String := do
  let some value ← IO.getEnv key | throw (IO.userError s!"missing {key}")
  if value.isEmpty then throw (IO.userError s!"empty {key}")
  pure value

def dimacs (s : String) : Except String DB := do
  let ["p","cnf",vars,count] :: rows :=
    ((s.splitOn "\n").map tokens).filter (!·.isEmpty) | throw "CNF header"
  let some n := vars.toNat? | throw "variable count"
  unless count.toNat? == some rows.length do throw "CNF row count"
  rows.mapM (parseRow n)

-- Keep the original String parser and proof verifier in this statement.
-- A reply is classified by its entire first nonblank record.
def records (s : String) := ((s.splitOn "\n").map tokens).filter (!·.isEmpty)

def reportsModel (s : String) : Prop :=
  (records s).head? = some ["s", "SATISFIABLE"]

theorem reply_exact (text out : String) (f : DB) (parsed : dimacs text = .ok f)
    (checked : verifyOutput text out = .ok true) : HasModel f ↔ reportsModel out := by
  unfold dimacs at parsed
  unfold verifyOutput at checked
  unfold reportsModel records
  dsimp only at checked
  generalize ((text.splitOn "\n").map tokens).filter (!·.isEmpty) = lines at parsed checked
  generalize ((out.splitOn "\n").map tokens).filter (!·.isEmpty) = reply at checked ⊢
  split at parsed
  next vars count body =>
    split at parsed
    next n hvar =>
      dsimp only at parsed
      split at parsed
      next hcount =>
        change body.mapM (parseRow n) = .ok f at parsed
        simp only [hvar, if_pos hcount, pure_bind, parsed] at checked
        simp only [Bind.bind, Except.bind] at checked
        split at checked
        next lits =>
          cases hp : parseRow n lits with
          | error e => rw [hp] at checked; contradiction
          | ok m =>
            rw [hp] at checked
            dsimp only at checked
            split at checked
            · have ok := Except.ok.inj checked
              exact iff_of_true (accepted_sat f m ok) rfl
            · contradiction
        next proof =>
          cases hp : proof.mapM (parseRow n) with
          | error e => rw [hp] at checked; contradiction
          | ok tr =>
            rw [hp] at checked
            have ok := Except.ok.inj checked
            exact iff_of_false (accepted_unsat (n+1) f tr ok) (by simp)
        next => contradiction
      next => contradiction
    next => contradiction
  next => contradiction

theorem reply_search_exact (text out : String) (f : DB) (parsed : dimacs text = .ok f)
    (checked : verifyOutput text out = .ok true) : search f = .unsat ↔ ¬reportsModel out :=
  (search_exact f).trans (not_congr (reply_exact text out f parsed checked))

theorem reported_trace (rt : Bool) (guard : Wire) (a b : Machine) (qa qb : Bundle)
    (xs : List Bundle) (text out : String)
    (parsed : dimacs text = .ok (query rt (violation guard a b qa qb xs)))
    (checked : verifyOutput text out = .ok true) :
    ¬reportsModel out ↔ ∀ v, value v guard = true → SameTrace v a b qa qb xs :=
  (reply_search_exact text out _ parsed checked).symm.trans (bounded_exact ..)

#print axioms reply_exact
#print axioms reply_search_exact
#print axioms reported_trace

def runTool (bin : String) (args : Array String) (general : Bool) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := bin
    args := args
    env := #[("LOGICSAT_PROFILE", if general then some "1" else none)] }

def bit (n k : Nat) : Bool := n.testBit k
def digit (b : Bool) := if b then "1" else "0"

def lhs (n : Nat) : Wire :=
  ((List.range 4).filter (bit n)).foldr (fun k rest =>
    let lit := fun i => if bit k i then Wire.pin i else Wire.inv (.pin i)
    disj (.bin false (lit 0) (lit 1)) rest) (.bit false)

def rhs (n : Nat) : Wire :=
  let c := fun k => Wire.bit (bit n k)
  mux (.pin 1) (mux (.pin 0) (c 3) (c 2)) (mux (.pin 0) (c 1) (c 0))

def design (n : Nat) (left : Bool) : String :=
  let term := fun k =>
    let signal := fun i name => (if bit k i then "" else "~") ++ name
    "(" ++ signal 0 "a" ++ " & " ++ signal 1 "b" ++ ")"
  let c := fun k => "1'b" ++ digit (bit n k)
  let xs := ((List.range 4).filter (bit n)).map term
  let body := if left then (if xs.isEmpty then "1'b0" else String.intercalate " | " xs)
    else s!"b ? (a ? {c 3} : {c 2}) : (a ? {c 1} : {c 0})"
  s!"module m(input a,input b,output y); assign y={body}; endmodule\n"

def verifyRTL (i j : Nat) (result : IO.Process.Output) : Bool := Id.run do
  let lines := (result.stdout.splitOn "\n").filter
    (fun s => !s.isEmpty && !s.startsWith "c ")
  if i == j then return result.exitCode == 0 && lines == ["s EQUIVALENT"]
  if result.exitCode != 1 then return false
  return (List.range 4).any fun k =>
    bit i k != bit j k &&
    lines == ["s COUNTEREXAMPLE", "v 1 a " ++ digit (bit k 0),
      "v 1 b " ++ digit (bit k 1), s!"v 1 y gold={digit (bit i k)} gate={digit (bit j k)}"]

def checkAnswer (answer : Answer) (expectSat : Bool) : Bool :=
  match answer with
  | .model _ => expectSat
  | .unsat => !expectSat
  | .unknown => false

-- Pin identifiers 2 and 3 belong to a,b in these two-port fixtures only.
def replayPins (i j k : Nat) (v : Val) : Bool :=
  let t := (v 2).toNat + 2*(v 3).toNat
  (k == 4 || k == t) && bit i t != bit j t

def verifyFormula (file exe : String) (i j k : Nat) (expectSat general : Bool) : IO Unit := do
  let text ← IO.FS.readFile file
  let .ok f := dimacs text | throw (IO.userError s!"parse failed {file}")
  let answer := search f
  ensure (checkAnswer answer expectSat) s!"reference search disagrees {file}"
  if let .model v := answer then
    ensure (f.all (fun c => c.any (val v))) s!"model failed {file}"
    ensure (replayPins i j k v) s!"reference input replay failed {file}"
  let out ← runTool exe #["sat", file] general
  IO.FS.writeFile (file ++ ".reply") out.stdout
  ensure (out.exitCode == 0 && (out.stdout.startsWith "s SATISFIABLE\n") == expectSat &&
    (verifyOutput text out.stdout).toOption == some true) s!"uncertified reply {file}"

  if expectSat then
    let some model := (out.stdout.splitOn "\n").find? (·.startsWith "v ")
      | throw (IO.userError s!"no model {file}")
    let fields := tokens model
    let v := fun x : Nat => fields.contains (toString x)
    ensure (replayPins i j k v) s!"production input replay failed {file}"

def boundary (folder tag bin : String) (general : Bool) : IO Unit := do
  let base := s!"{folder}/{tag}"
  let impossible ← runTool bin #["sat","m",s!"{folder}/left10.v","-set","a","0",
    "-set","y","1","-prove","y","1","-verify"] general
  IO.FS.writeFile (base ++ ".inconsistent") (impossible.stdout ++ impossible.stderr)
  ensure (impossible.exitCode == 2 &&
    (impossible.stderr.splitOn "unsatisfiable assumptions").length > 1)
    s!"invalid domain not rejected {tag}"
  for depth in [1,2] do
    let out ← runTool bin #["equiv","m",s!"{folder}/capture.v","--",s!"{folder}/zero.v",
      "-reset","rst","1","-seq", toString depth,"-verify"] general
    IO.FS.writeFile s!"{base}-{depth}.sequential" out.stdout
    let lines := out.stdout.splitOn "\n"
    if depth == 1 then
      ensure (out.exitCode == 0 && lines.contains "s BOUNDED 1") s!"bad first frame {tag}"
    else
      ensure (out.exitCode == 1 && ["s COUNTEREXAMPLE","c first_diff frame=2 signals=y",
        "v 1 a 1","v 1 y gold=0 gate=0","v 2 y gold=1 gate=0"].all lines.contains)
        s!"bad first mismatch {tag}"

-- Enumerate all sets of the nine normalized clauses on variables 1,2.
-- These identifiers belong to DIMACS here; no RTL terminal is reserved.
def normalDB (mask : Nat) : DB :=
  ((List.range 9).filter (bit mask)).map fun c =>
    let literal := fun id digit => if digit == 0 then [] else [(id, digit == 2)]
    literal 1 (c / 3) ++ literal 2 (c % 3)

def writeDB (f : DB) : String :=
  s!"p cnf 2 {f.length}\n" ++ String.join (f.map fun c =>
    String.join (c.map fun l => (if l.2 then "-" else "") ++ toString l.1 ++ " ") ++ "0\n")

def exhaustiveCNF (folder : String) (binaries : List (String × String × Bool)) : IO Unit := do
  for mask in [:512] do
    let f := normalDB mask
    let expected := (List.range 4).any fun k =>
      f.all fun row => row.any (val (fun i => bit k (i-1)))
    let text := writeDB f
    let file := s!"{folder}/normalized-{mask}.cnf"
    IO.FS.writeFile file text
    ensure (checkAnswer (search f) expected) s!"normalized search {mask}"
    for (tag, bin, general) in binaries do
      let out ← runTool bin #["sat",file] general
      IO.FS.writeFile (file ++ "." ++ tag) out.stdout
      ensure (out.exitCode == 0 && (out.stdout.startsWith "s SATISFIABLE\n") == expected &&
        (verifyOutput text out.stdout).toOption == some true) s!"normalized {tag} {mask}"
  IO.println "NORMALIZED=512 REPLIES=1536"

def exercise (folder rust rattle : String) : IO Unit := do
  IO.FS.createDir folder
  for i in [:16] do
    IO.FS.writeFile s!"{folder}/left{i}.v" (design i true)
    IO.FS.writeFile s!"{folder}/right{i}.v" (design i false)
    for k in [:4] do
      ensure (value (bit k) (lhs i) == bit i k && value (bit k) (rhs i) == bit i k)
        s!"test generator {i} {k}"
  for (name, data) in [("capture","a"), ("zero","1'b0")] do
    IO.FS.writeFile s!"{folder}/{name}.v"
      s!"module m(input clk,input rst,input a,output reg y); always @(posedge clk) if (rst) y <= 1'b0; else y <= {data}; endmodule\n"
  let binaries := [("rust",rust,false),("rattle",rattle,false),("general",rattle,true)]
  exhaustiveCNF folder binaries
  for (tag, bin, general) in binaries do boundary folder tag bin general
  for i in [:16] do
    for j in [:16] do
      let args := #["m",s!"{folder}/left{i}.v","--",s!"{folder}/right{j}.v"]
      let bad := Wire.bin true (lhs i) (rhs j)
      for (tag, bin, general) in binaries do
        let base := s!"{folder}/{tag}-{i}-{j}"
        let result ← runTool bin (#["equiv"] ++ args ++ #["-verify"]) general
        IO.FS.writeFile (base ++ ".equiv") result.stdout
        ensure (verifyRTL i j result) s!"bad top-level decision {base}"
        unless general do
          let answer := search (query (tag == "rattle") bad)
          ensure (checkAnswer answer (i != j)) s!"Lean RTL decision {base}"
          if let .model v := answer then
            ensure (value (pins v) bad) s!"Lean RTL replay {base}"
        for k in [:5] do
          let fixed := if k == 4 then #[] else
            #["-set","a",digit (bit k 0),"-set","b",digit (bit k 1)]
          let cnf ← runTool bin (#["cnf"] ++ args ++ fixed) general
          let file := s!"{base}-{k}.cnf"
          IO.FS.writeFile file cnf.stdout
          ensure (cnf.exitCode == 0) s!"CNF failed {file}"
          let expected := if k == 4 then i != j else bit i k != bit j k
          verifyFormula file bin i j k expected general
    IO.println s!"checked table {i}"
  IO.println "RTL_DECISIONS=768 CNF_REPLIES=3840 REFERENCE_MITERS=512 BOUNDARIES=9"

#eval do
  let folder ← required "LOGICSAT_OUT"
  let rust ← required "LOGICSAT_RUST"
  let rattle ← required "LOGICSAT_RATTLE"
  exercise folder rust rattle

end DecisionReplay
