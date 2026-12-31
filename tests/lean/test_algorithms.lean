import Std

/-! Executable mathematical models for LogicSAT. No solver or benchmark is imported. -/
namespace LogicSAT

-- Each pair contains the two values of one defined output bit.
def mismatch : List (Bool × Bool) → Bool
  | [] => false
  | (x, y) :: tail => (x != y) || mismatch tail

theorem mismatch_zero (xs : List (Bool × Bool)) :
    mismatch xs = false ↔ ∀ p ∈ xs, p.1 = p.2 := by
  induction xs with
  | nil => simp [mismatch]
  | cons p xs ih =>
    obtain ⟨x, y⟩ := p
    simp [mismatch, ih]

theorem split_control (b d : Bool) :
    ((d && !b) || (d && b)) = d := by
  cases b <;> cases d <;> decide

-- Clause order follows Logic::emit_cnf. Literals here already include their sign.
def andRows (a b y : Bool) : Bool :=
  (!y || a) && (!y || b) && (y || !a || !b)

def xorRows (a b y : Bool) : Bool :=
  (!y || a || b) && (!y || !a || !b) && (y || a || !b) && (y || !a || b)

theorem and_rows_exact (a b y : Bool) : andRows a b y = true ↔ y = (a && b) := by
  cases a <;> cases b <;> cases y <;> decide

theorem xor_rows_exact (a b y : Bool) : xorRows a b y = true ↔ y = (a != b) := by
  cases a <;> cases b <;> cases y <;> decide

-- An expression is the unfolding of a concrete gate cone. No sharing cost is
-- inferred from this tree. A variable index is the original input position.
inductive Expr where
  | lit (b : Bool)
  | var (i : Nat)
  | inv (x : Expr)
  | gate (op : Bool → Bool → Bool) (x y : Expr)

abbrev Env := Nat → Bool

def eval (v : Env) : Expr → Bool
  | .lit b => b
  | .var i => v i
  | .inv x => !(eval v x)
  | .gate op x y => op (eval v x) (eval v y)

def uses (i : Nat) : Expr → Prop
  | .lit _ => False
  | .var j => i = j
  | .inv x => uses i x
  | .gate _ x y => uses i x ∨ uses i y

theorem cone_agreement (e : Expr) (u v : Env)
    (h : ∀ i, uses i e → u i = v i) : eval u e = eval v e := by
  induction e with
  | lit => rfl
  | var j => exact h j rfl
  | inv x ih => exact congrArg (!·) (ih h)
  | gate op x y hx hy =>
    simp only [eval, hx (fun i hi => h i (Or.inl hi)), hy (fun i hi => h i (Or.inr hi))]

-- Collect input indices once. This list models a marked set, not its time cost.
def mark : Expr → List Nat → List Nat
  | .lit _, s => s
  | .var i, s => if i ∈ s then s else i :: s
  | .inv x, s => mark x s
  | .gate _ x y, s => mark y (mark x s)

theorem mark_exact (e : Expr) (s : List Nat) (i : Nat) :
    i ∈ mark e s ↔ uses i e ∨ i ∈ s := by
  induction e generalizing s with
  | lit => simp [mark, uses]
  | var j =>
    simp only [mark, uses]
    split
    · rename_i hj
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ hj) id⟩
    · exact List.mem_cons
  | inv x ih => exact ih s
  | gate op x y hx hy =>
    simp only [mark, hx, hy, uses, or_assoc, or_comm, or_left_comm]

theorem mark_nodup (e : Expr) (s : List Nat) (h : s.Nodup) : (mark e s).Nodup := by
  induction e generalizing s with
  | lit => exact h
  | var j =>
    simp only [mark]
    split
    · exact h
    · exact List.nodup_cons.mpr ⟨by assumption, h⟩
  | inv x ih => exact ih s h
  | gate op x y hx hy => exact hy _ (hx s h)

def put (i : Nat) (b : Bool) (v : Env) : Env :=
  fun j => if j = i then b else v j

-- For the proof only. Implementations can stream assignments in packed blocks.
def enumerate : List Nat → List Env
  | [] => [fun _ => false]
  | i :: rest =>
    let tail := enumerate rest
    tail.map (put i false) ++ tail.map (put i true)

theorem enumeration_size (s : List Nat) : (enumerate s).length = 2 ^ s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [enumerate, ih, Nat.pow_succ, Nat.mul_two]

theorem enumeration_covers (s : List Nat) (v : Env) :
    ∃ u ∈ enumerate s, ∀ i ∈ s, u i = v i := by
  induction s with
  | nil => exact ⟨fun _ => false, by simp [enumerate], by simp⟩
  | cons j s ih =>
    obtain ⟨u, hu, agree⟩ := ih
    refine ⟨put j (v j) u, ?_, ?_⟩
    · cases v j with
      | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
      | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
    · intro i hi
      by_cases eq : i = j
      · simp [put, eq]
      · simp [put, eq, agree i ((List.mem_cons.mp hi).resolve_left eq)]

theorem projected_search (e : Expr) (s : List Nat) (cover : ∀ i, uses i e → i ∈ s) :
    (∃ v, eval v e = true) ↔ ∃ u ∈ enumerate s, eval u e = true := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu, agree⟩ := enumeration_covers s v
    exact ⟨u, hu, (cone_agreement e u v (fun i hi => agree i (cover i hi))).trans hv⟩
  · rintro ⟨u, _, hu⟩
    exact ⟨u, hu⟩

theorem marked_search (e : Expr) :
    (∃ v, eval v e = true) ↔ ∃ u ∈ enumerate (mark e []), eval u e = true :=
  projected_search e _ (fun i hi => (mark_exact e [] i).mpr (Or.inl hi))

theorem outside_zero (s : List Nat) (u : Env) (hu : u ∈ enumerate s)
    (i : Nat) (hi : i ∉ s) : u i = false := by
  induction s generalizing u with
  | nil =>
    simp only [enumerate, List.mem_singleton] at hu
    rw [hu]
  | cons j s ih =>
    simp only [enumerate, List.mem_append, List.mem_map] at hu
    simp only [List.mem_cons, not_or] at hi
    rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [put, hi.1, ih v hv hi.2]

def rank (v : Env) : List Nat → Nat
  | [] => 0
  | i :: rest => (if v i then 2^i else 0) + rank v rest

-- A minimum in the projected set is minimum in the original numeric order.
theorem projected_minimum (e : Expr) (s order : List Nat)
    (cover : ∀ i, uses i e → i ∈ s)
    (best : Env) (hit : eval best e = true)
    (least : ∀ u ∈ enumerate s, eval u e = true → rank best order ≤ rank u order) :
    eval best e = true ∧ ∀ v, eval v e = true → rank best order ≤ rank v order := by
  refine ⟨hit, ?_⟩
  intro v hv
  obtain ⟨u, hu, agree⟩ := enumeration_covers s v
  have same := cone_agreement e u v (fun i hi => agree i (cover i hi))
  apply Nat.le_trans (least u hu (same.trans hv))
  clear least
  induction order with
  | nil => exact Nat.le_refl _
  | cons i rest ih =>
    simp only [rank]
    apply Nat.add_le_add _ ih
    by_cases h : i ∈ s
    · simp [agree i h]
    · simp [outside_zero s u hu i h]

-- Independent support for each output, including its constraints.
theorem split_search (es : List Expr) (s : Expr → List Nat)
    (cover : ∀ e ∈ es, ∀ i, uses i e → i ∈ s e) :
    (∃ v, ∃ e ∈ es, eval v e = true) ↔
    ∃ e ∈ es, ∃ u ∈ enumerate (s e), eval u e = true := by
  constructor
  · rintro ⟨v, e, he, hv⟩
    exact ⟨e, he, (projected_search e _ (cover e he)).mp ⟨v, hv⟩⟩
  · rintro ⟨e, he, u, _, hu⟩
    exact ⟨u, e, he, hu⟩

theorem wide_batches (k : Nat) : 2 ^ (8 + k) / 256 = 2 ^ k := by
  rw [Nat.pow_add, Nat.mul_comm]
  change 2 ^ k * 256 / 256 = _
  omega

theorem batch_ratio (k r : Nat) :
    2 ^ (8 + (k + r)) / 256 = (2 ^ (8 + k) / 256) * 2 ^ r := by
  rw [wide_batches, wide_batches, Nat.pow_add]

theorem lane_index (i : Nat) :
    i = (i / 256) * 256 + (i % 256 / 64) * 64 + i % 64 ∧
    i % 256 / 64 < 4 ∧ i % 64 < 64 := by omega

-- Fixed-width addition. A leaf is the value of a full-width operand.
inductive SumTree where
  | leaf (a : Nat)
  | plus (l r : SumTree)

def modular (m : Nat) : SumTree → Nat
  | .leaf a => a % m
  | .plus l r => (modular m l + modular m r) % m

def flatten : SumTree → List Nat
  | .leaf a => [a]
  | .plus l r => flatten l ++ flatten r

-- Specification of a single left-to-right emission into a final buffer.
def collect : SumTree → List Nat → List Nat
  | .leaf a, tail => a :: tail
  | .plus l r, tail => collect l (collect r tail)

theorem collect_correct (t : SumTree) (tail : List Nat) :
    collect t tail = flatten t ++ tail := by
  induction t generalizing tail with
  | leaf => rfl
  | plus l r hl hr => simp [collect, hl, hr, flatten, List.append_assoc]

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem total_append (xs ys : List Nat) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

theorem total_perm {xs ys : List Nat} (h : xs.Perm ys) : total xs = total ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [total, ih]
  | swap x y zs => simp only [total, Nat.add_left_comm y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem modular_flatten (m : Nat) (t : SumTree) :
    modular m t = total (flatten t) % m := by
  induction t with
  | leaf => simp [modular, flatten, total]
  | plus l r hl hr =>
    simp only [modular, hl, hr, flatten, total_append]
    exact (Nat.add_mod _ _ _).symm

theorem equal_multisets (w : Nat) (l r : SumTree)
    (h : (collect l []).Perm (collect r [])) :
    modular (2 ^ w) l = modular (2 ^ w) r := by
  simp only [collect_correct, List.append_nil] at h
  rw [modular_flatten, modular_flatten, total_perm h]

theorem duplicate_carry (i x : Nat) :
    2 ^ i * x + 2 ^ i * x = 2 ^ (i+1) * x := by
  rw [Nat.pow_succ, Nat.mul_assoc, Nat.two_mul, Nat.mul_add]

theorem carry_reuse (m a b : Nat) (ha : a < m) (hb : b < m) :
    (a + b) % m < b ↔ m ≤ a + b := by
  by_cases h : a + b < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ a + b),
        Nat.mod_eq_of_lt (by omega : a + b - m < m)]
    omega

-- Number of operand IDs emitted by fresh intermediate lists vs one final list.
def copied : SumTree → Nat
  | .leaf _ => 0
  | .plus l r => copied l + copied r + (flatten l).length + (flatten r).length

def emitted : SumTree → Nat
  | .leaf _ => 1
  | .plus l r => emitted l + emitted r

theorem emit_count (t : SumTree) : emitted t = (collect t []).length := by
  simp only [collect_correct, List.append_nil]
  induction t with
  | leaf => rfl
  | plus l r hl hr => simp [emitted, flatten, hl, hr]

def chain : Nat → SumTree
  | 0 => .leaf 0
  | n+1 => .plus (chain n) (.leaf (n+1))

theorem chain_cost (n : Nat) :
    emitted (chain n) = n + 1 ∧ 2 * copied (chain n) = n * (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have len := emit_count (chain n)
    simp only [collect_correct, List.append_nil] at len
    simp only [chain, emitted, copied, flatten, List.length_cons, List.length_nil,
      Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
    omega

-- Signed non-restoring state and one restoring step over mathematical integers.
def corrected (d s : Int) : Int := if s < 0 then s + d else s

theorem nonrestoring (d s b : Int) :
    (if s < 0 then 2*s+b+d else 2*s+b-d) = 2 * corrected d s + b - d := by
  unfold corrected
  split <;> omega

def digit (d r b : Nat) : Nat := if 2*r+b < d then 0 else 1
def nextRem (d r b : Nat) : Nat := if 2*r+b < d then 2*r+b else 2*r+b-d

theorem div_step (d r b : Nat) (hr : r < d) (hb : b ≤ 1) :
    2*r+b = digit d r b * d + nextRem d r b ∧ nextRem d r b < d := by
  unfold digit nextRem
  split <;> simp only [Nat.zero_mul, Nat.one_mul] <;> omega

-- Each state stores the consumed prefix, quotient and remainder.
structure DivState where
  value : Nat
  q : Nat
  r : Nat

def valid (d : Nat) (s : DivState) : Prop := s.value = s.q * d + s.r ∧ s.r < d

def advance (d : Nat) (s : DivState) (b : Bool) : DivState :=
  ⟨2*s.value+b.toNat, 2*s.q+digit d s.r b.toNat, nextRem d s.r b.toNat⟩

theorem div_invariant (d : Nat) (s : DivState) (h : valid d s) (bits : List Bool) :
    valid d (bits.foldl (advance d) s) := by
  induction bits generalizing s with
  | nil => exact h
  | cons b rest ih =>
    apply ih
    have step := div_step d s.r b.toNat h.2 (by cases b <;> decide)
    refine ⟨?_, step.2⟩
    simp only [advance, h.1, Nat.add_mul, Nat.mul_assoc]
    omega

theorem div_result (d : Nat) (hd : 0 < d) (bits : List Bool) :
    let s := bits.foldl (advance d) ⟨0, 0, 0⟩
    s.q = s.value / d ∧ s.r = s.value % d := by
  let s := bits.foldl (advance d) ⟨0, 0, 0⟩
  have h : valid d s := div_invariant d ⟨0, 0, 0⟩ ⟨by simp, hd⟩ bits
  change s.q = s.value / d ∧ s.r = s.value % d
  rw [h.1, Nat.add_comm (s.q * d), Nat.add_mul_div_right _ _ hd,
      Nat.div_eq_of_lt h.2, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h.2]
  exact ⟨rfl, rfl⟩

-- A new generation substitutes for clearing all slots of the BDD lift map.
abbrev Table := Nat → Nat × Int

def lookup (t : Table) (epoch i : Nat) : Int :=
  if (t i).1 = epoch then (t i).2 else 0

def store (t : Table) (epoch i : Nat) (x : Int) : Table :=
  fun j => if j = i then (epoch, x) else t j

theorem fresh_empty (t : Table) (epoch : Nat) (fresh : ∀ i, (t i).1 < epoch) :
    ∀ i, lookup t epoch i = 0 := by
  intro i
  simp [lookup, Nat.ne_of_lt (fresh i)]

def writeAll (epoch : Nat) (t : Table) (xs : List (Nat × Int)) : Table :=
  xs.foldl (fun acc p => store acc epoch p.1 p.2) t

def denseWrites (f : Nat → Int) (xs : List (Nat × Int)) : Nat → Int :=
  xs.foldl (fun acc p j => if j = p.1 then p.2 else acc j) f

theorem same_reads (epoch : Nat) (t : Table) (f : Nat → Int)
    (h : ∀ i, lookup t epoch i = f i) (xs : List (Nat × Int)) :
    ∀ i, lookup (writeAll epoch t xs) epoch i = denseWrites f xs i := by
  induction xs generalizing t f with
  | nil => exact h
  | cons p xs ih =>
    simp only [writeAll, denseWrites, List.foldl_cons]
    apply ih
    intro j
    by_cases eq : j = p.1
    · simp [lookup, store, eq]
    · simpa [lookup, store, eq] using h j

theorem stage_reads (epoch : Nat) (t : Table) (fresh : ∀ i, (t i).1 < epoch)
    (xs : List (Nat × Int)) :
    ∀ i, lookup (writeAll epoch t xs) epoch i = denseWrites (fun _ => 0) xs i :=
  same_reads epoch t _ (fresh_empty t epoch fresh) xs

theorem next_fresh (epoch : Nat) (t : Table) (fresh : ∀ i, (t i).1 < epoch)
    (xs : List (Nat × Int)) :
    ∀ i, (writeAll epoch t xs i).1 < epoch + 1 := by
  suffices bound : ∀ u : Table, (∀ i, (u i).1 ≤ epoch) →
      ∀ i, (writeAll epoch u xs i).1 ≤ epoch from
    fun i => Nat.lt_succ_of_le (bound t (fun j => Nat.le_of_lt (fresh j)) i)
  induction xs with
  | nil => exact fun _ h => h
  | cons p xs ih =>
    intro u h
    simp only [writeAll, List.foldl_cons]
    apply ih
    intro j
    by_cases eq : j = p.1
    · simp [store, eq]
    · simpa [store, eq] using h j

-- Write counts only. Each stamped write updates two equal-sized fields.
theorem stamp_break_even (slots stages writes : Nat) :
    slots + 2*writes < stages*slots + writes ↔ slots + writes < stages*slots := by
  omega

-- Reset relation and one-step closure imply equality on every natural frame.
theorem trace_agreement {A B I O : Type} (rel : A → B → Prop)
    (nextA : A → I → A) (nextB : B → I → B)
    (outA : A → I → O) (outB : B → I → O)
    (step : ∀ a b x, rel a b → outA a x = outB b x ∧ rel (nextA a x) (nextB b x))
    (a : Nat → A) (b : Nat → B) (x : Nat → I)
    (init : rel (a 0) (b 0))
    (ha : ∀ n, a (n+1) = nextA (a n) (x n))
    (hb : ∀ n, b (n+1) = nextB (b n) (x n)) :
    ∀ n, outA (a n) (x n) = outB (b n) (x n) := by
  have inv : ∀ n, rel (a n) (b n) := by
    intro n
    induction n with
    | zero => exact init
    | succ n ih =>
      rw [ha, hb]
      exact (step _ _ (x n) ih).2
  intro n
  exact (step _ _ (x n) (inv n)).1

-- Boundary checks. Each rejects an unsound generalization.
example : eval (fun _ => true) (.var 0) = true ∧
    ∀ u ∈ enumerate [], eval u (.var 0) = false := by simp [enumerate, eval]

example : ((255 + 1) % 256) % 512 ≠ (255 + 1) % 512 := by decide

example : (true || false) = true ∧ (false || true) = true ∧
    (false || false) = false := by decide

example : lookup (fun _ => (1, 7)) 1 0 ≠ 0 := by decide

#print axioms mismatch_zero
#print axioms split_control
#print axioms and_rows_exact
#print axioms xor_rows_exact
#print axioms cone_agreement
#print axioms mark_exact
#print axioms mark_nodup
#print axioms enumeration_size
#print axioms enumeration_covers
#print axioms projected_search
#print axioms marked_search
#print axioms outside_zero
#print axioms projected_minimum
#print axioms split_search
#print axioms wide_batches
#print axioms batch_ratio
#print axioms lane_index
#print axioms collect_correct
#print axioms total_append
#print axioms total_perm
#print axioms modular_flatten
#print axioms equal_multisets
#print axioms duplicate_carry
#print axioms carry_reuse
#print axioms emit_count
#print axioms chain_cost
#print axioms nonrestoring
#print axioms div_step
#print axioms div_invariant
#print axioms div_result
#print axioms fresh_empty
#print axioms same_reads
#print axioms stage_reads
#print axioms next_fresh
#print axioms stamp_break_even
#print axioms trace_agreement

end LogicSAT
