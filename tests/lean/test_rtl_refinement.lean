import tests.lean.test_decision_chain

/-! Production operator tables, comment boundaries and a token-level
expression fragment with a proof down to the checked CNF query. -/
namespace RTLRefinement
open DecisionChain
open Lean Elab Term

-- Accept the current match-arm grammar only. Check the recursive binding
-- threshold separately, so switching associativity fails the extraction.
private def extractLevels (source : String) (fast : Bool) :
    Except String (List (String × Nat)) := do
  let marker := if fast then "fn prec(op: &str) -> u8 {\n    match op {"
                else "let level = match self.peek() {"
  let stop := if fast then "_ => 0," else "_ => break,"
  let recursion := if fast then "let right = self.expr(p + 1)?;"
                   else "let b = self.expr(level + 1)?;"
  let [_, rest] := source.splitOn marker | throw "missing unique precedence match"
  let body :: _ :: _ := rest.splitOn stop | throw "missing precedence terminator"
  unless (rest.splitOn recursion).length == 2 do throw "right operand threshold changed"
  let mut pairs := []
  for arm in body.splitOn "," do
    if arm.trim != "" then
      let [ops, field] := arm.splitOn "=>" | throw "invalid match arm"
      let some level := field.trim.toNat? | throw "expected a numeric precedence"
      let names := ops.splitOn "\""
      for (name, idx) in names.zipIdx do
        if idx % 2 == 1 then
          if name.isEmpty then throw "empty operator"
          pairs := pairs ++ [(name, level)]
        else if name.trim != "" && name.trim != "|" then throw "unexpected match syntax"
  return pairs

elab "levels% " file:str fast:num : term => do
  let source ← IO.FS.readFile file.getString
  match extractLevels (source.replace "\r\n" "\n") (fast.getNat == 1) with
  | .ok levels => return toExpr levels
  | .error msg => throwError "{msg}"

def rustLevels := levels% "rust/src/rtl.rs" 0
def generalLevels := levels% "rattle/src/general/rtl.rt" 0
def fastLevels := levels% "rattle/src/rtl.rt" 1

def expected : List (String × Nat) :=
  [("||",1), ("&&",2), ("|",3), ("^",4), ("~^",4), ("^~",4), ("&",5),
   ("==",6), ("!=",6), ("===",6), ("!==",6), ("<",7), (">",7), ("<=",7),
   (">=",7), ("<<",8), (">>",8), ("<<<",8), (">>>",8), ("+",9), ("-",9),
   ("*",10), ("/",10), ("%",10), ("**",11)]

theorem shared_table : rustLevels = expected ∧ generalLevels = expected := by decide

theorem fast_table : fastLevels = [("?",1)] ++
    ((expected.filter (fun p => !["===","!==","<<<",">>>","/","%","**"].contains p.1)).map
      (fun p => (p.1, p.2+1))) := by decide

theorem nesting (left right : Nat) :
    (right+1 ≥ (left+1)+1 ↔ right > left) ∧
    (right ≥ left+1 ↔ right > left) := by omega

-- A quoted body consists of ordinary characters or escaped pairs.
-- The returned suffix starts immediately after the closing quote.
inductive Quoted : List Char → Prop where
  | empty : Quoted []
  | plain (c : Char) (rest : List Char) (normal : c ≠ '"' ∧ c ≠ '\\')
      (tail : Quoted rest) : Quoted (c :: rest)
  | escape (c : Char) (rest : List Char) (tail : Quoted rest) :
      Quoted ('\\' :: c :: rest)

def scanString : Bool → List Char → Option (List Char)
  | _, [] => none
  | escape, c :: cs =>
    if !escape && c == '"' then some cs
    else scanString (!escape && c == '\\') cs

theorem string_boundary {body : List Char} (h : Quoted body) (tail : List Char) :
    scanString false (body ++ '"' :: tail) = some tail := by
  induction h with
  | empty => rfl
  | plain c rest normal _ ih =>
    have esc : (c == '\\') = false := by simpa using normal.2
    simp [scanString, normal.1, esc, ih]
  | escape c rest _ ih => simp [scanString, ih]

theorem missing_quote {body : List Char} (h : Quoted body) :
    scanString false body = none := by
  induction h with
  | empty => rfl
  | plain c rest normal _ ih =>
    have esc : (c == '\\') = false := by simpa using normal.2
    simp [scanString, normal.1, esc, ih]
  | escape c rest _ ih => simp [scanString, ih]

def space (c : Char) : Bool := [' ', '\t', '\n', '\r', Char.ofNat 12].contains c

theorem escaped_boundary (name tail : List Char) (ws : Char)
    (clean : ∀ c ∈ name, space c = false) (stop : space ws = true) :
    (name ++ ws :: tail).takeWhile (fun c => !space c) = name := by
  induction name with
  | nil => simp [stop]
  | cons c rest ih =>
    have first := clean c (by simp)
    have others := ih (fun k mem => clean k (by simp [mem]))
    simp [first, others]

example : scanString false "a\\\"/*//*)\"rest".toList = some "rest".toList := by decide
example : scanString false "open \\".toList = none := by decide

-- A canonical, closed two-state syntax. Delimiters are actual input
-- characters, so parse/render also checks full consumption of the module.
inductive TermTree where
  | a
  | b
  | inv (x : TermTree)
  | both (x y : TermTree)
  | parity (x y : TermTree)
deriving DecidableEq, Repr

def render : TermTree → List Char
  | .a => ['a']
  | .b => ['b']
  | .inv x => '~' :: render x
  | .both x y => '(' :: (render x ++ '&' :: (render y ++ [')']))
  | .parity x y => '(' :: (render x ++ '^' :: (render y ++ [')']))

def depth : TermTree → Nat
  | .a | .b => 1
  | .inv x => depth x + 1
  | .both x y | .parity x y => max (depth x) (depth y) + 1

def readTerm : Nat → List Char → Option (TermTree × List Char)
  | 0, _ => none
  | _+1, [] => none
  | n+1, c :: tail =>
    if c = 'a' then some (.a,tail)
    else if c = 'b' then some (.b,tail)
    else if c = '~' then do
      let (x, rest) ← readTerm n tail
      return (.inv x, rest)
    else if c = '(' then
      match readTerm n tail with
      | some (x, op :: rest) =>
        match readTerm n rest with
        | some (y, close :: more) =>
          if close ≠ ')' then none
          else if op = '&' then some (.both x y, more)
          else if op = '^' then some (.parity x y, more)
          else none
        | _ => none
      | _ => none
    else none

theorem parse_render (e : TermTree) (n : Nat) (tail : List Char) (budget : depth e ≤ n) :
    readTerm n (render e ++ tail) = some (e, tail) := by
  induction e generalizing n tail with
  | a | b => cases n <;> simp_all [depth, render, readTerm]
  | inv e ih =>
    cases n with
    | zero => simp [depth] at budget
    | succ n =>
      simp only [depth, Nat.succ_le_succ_iff] at budget
      simp [render, readTerm, ih n tail budget]
  | both x y hx hy | parity x y hx hy =>
    cases n with
    | zero => simp [depth] at budget
    | succ n =>
      simp only [depth, Nat.succ_le_succ_iff, Nat.max_le] at budget
      simp [render, List.append_assoc, readTerm, hx n _ budget.1, hy n _ budget.2]

def header := "module m(input a,input b,output y); assign y=".toList
def ending := "; endmodule".toList
def moduleText (e : TermTree) := header ++ (render e ++ ending)

def parseModule (text : List Char) : Option TermTree := do
  if text.take header.length != header then none else
    let (e, tail) ← readTerm text.length (text.drop header.length)
    if tail == ending then some e else none

theorem depth_bound (e : TermTree) : depth e ≤ (render e).length := by
  induction e <;> simp only [render, depth, List.length_append, List.length_cons, List.length_nil] <;>
    omega

theorem parse_module (e : TermTree) : parseModule (moduleText e) = some e := by
  have budget : depth e ≤ (moduleText e).length := by
    have := depth_bound e
    simp only [moduleText, List.length_append]
    omega
  have headOK : (moduleText e).take header.length = header := by simp [moduleText]
  have tailOK : (moduleText e).drop header.length = render e ++ ending := by simp [moduleText]
  simp [parseModule, headOK, tailOK, parse_render e _ ending budget]

theorem read_consumes (n : Nat) (text : List Char) (e : TermTree) (tail : List Char)
    (accepted : readTerm n text = some (e,tail)) : text = render e ++ tail := by
  induction n generalizing text e tail with
  | zero => simp [readTerm] at accepted
  | succ n ih =>
    cases text with
    | nil => simp [readTerm] at accepted
    | cons c xs =>
      rw [readTerm] at accepted
      split at accepted
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
        subst c
        rfl
      split at accepted
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
        subst c
        rfl
      split at accepted
      · subst c
        cases first : readTerm n xs with
        | none => simp [first] at accepted
        | some pair =>
          obtain ⟨x, rest⟩ := pair
          simp [first] at accepted
          obtain ⟨rfl, rfl⟩ := accepted
          simp [render, ih _ _ _ first]
      split at accepted
      · subst c
        split at accepted
        next x op rest hx =>
          split at accepted
          next y close more hy =>
            split at accepted
            · contradiction
            next right =>
              have r : close = ')' := by simpa using right
              subst close
              split at accepted
              · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
                subst op
                simp [render, ih _ _ _ hx, ih _ _ _ hy]
              split at accepted
              · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj accepted)
                subst op
                simp [render, ih _ _ _ hx, ih _ _ _ hy]
              · contradiction
          next => contradiction
        next => contradiction
      · contradiction

theorem exact_consumption (text : List Char) (e : TermTree) :
    parseModule text = some e ↔ text = moduleText e := by
  constructor
  · intro h
    unfold parseModule at h
    split at h
    next => contradiction
    next hhead =>
      have prefixOk : text.take header.length = header := by simpa using hhead
      cases hbody : readTerm text.length (text.drop header.length) with
      | none => simp [hbody] at h
      | some pair =>
        obtain ⟨x, more⟩ := pair
        simp [hbody] at h
        obtain ⟨rfl, rfl⟩ := h
        have join := List.take_append_drop header.length text
        rw [prefixOk, read_consumes _ _ _ _ hbody] at join
        exact join.symm
  · intro h
    rw [h, parse_module]

def lowerTerm : TermTree → Wire
  | .a => .pin 0
  | .b => .pin 1
  | .inv x => .inv (lowerTerm x)
  | .both x y => .bin false (lowerTerm x) (lowerTerm y)
  | .parity x y => .bin true (lowerTerm x) (lowerTerm y)

def interpret (a b : Bool) : TermTree → Bool
  | .a => a
  | .b => b
  | .inv x => !(interpret a b x)
  | .both x y => interpret a b x && interpret a b y
  | .parity x y => interpret a b x != interpret a b y

theorem interpret_exact (v : Solver.Val) (e : TermTree) :
    value v (lowerTerm e) = interpret (v 0) (v 1) e := by
  induction e <;> simp_all [lowerTerm, value, interpret]

def compareText (rt : Bool) (a b : List Char) : Option Answer := do
  let x ← parseModule a
  let y ← parseModule b
  return search (query rt (.bin true (lowerTerm x) (lowerTerm y)))

theorem source_exact (rt : Bool) (x y : TermTree) :
    compareText rt (moduleText x) (moduleText y) = some .unsat ↔
    ∀ a b, interpret a b x = interpret a b y := by
  unfold compareText
  rw [parse_module, parse_module]
  change some (search (query rt (.bin true (lowerTerm x) (lowerTerm y)))) = some .unsat ↔ _
  rw [Option.some.injEq, search_exact, rtl_cnf]
  constructor
  · intro no a b
    let v : Solver.Val := fun i => if i = 0 then a else b
    apply Classical.byContradiction
    intro diff
    apply no
    exact ⟨v, by simp [value, interpret_exact, v, diff]⟩
  · rintro eq ⟨v, hit⟩
    simp [value, interpret_exact, eq] at hit

theorem compare_accepted (rt : Bool) (s t : List Char) (x y : TermTree)
    (left : parseModule s = some x) (right : parseModule t = some y) :
    compareText rt s t = some .unsat ↔ ∀ a b, interpret a b x = interpret a b y := by
  rw [(exact_consumption s x).mp left, (exact_consumption t y).mp right]
  exact source_exact rt x y

example : parseModule (moduleText .a ++ ['x']) = none := by decide
example : parseModule (header ++ ['(', 'a', '&', 'b'] ++ ending) = none := by decide

#print axioms shared_table
#print axioms fast_table
#print axioms nesting
#print axioms string_boundary
#print axioms missing_quote
#print axioms escaped_boundary
#print axioms parse_render
#print axioms depth_bound
#print axioms parse_module
#print axioms read_consumes
#print axioms exact_consumption
#print axioms interpret_exact
#print axioms source_exact
#print axioms compare_accepted
end RTLRefinement
