-- SPDX-License-Identifier: MPL-2.0
/-
Lean leg (route: re-proved) of KyqMeasure.agda, rows 21 to 32 of the spine
census: 12 of 12.  No axiom.  Imports CodecCanon.lean.

Correspondence choices: + is Nat addition (Agda's recurses on the left);
`maxN` is Agda's `max`; ≤ᵇ is `Nat.ble`; if_then_else_ is a match on Bool;
Maybe is Option.  Agda's modules `Fold` and `Measured` are functions of a
`Measure`.
-/
import CodecCanon

namespace KyqMeasure
open CodecCanon

structure Measure (Num : Type) where
  op    : Nat → Nat → Nat
  e     : Nat
  swap  : ∀ a b c, op a (op b c) = op b (op a c)
  mnull : Nat
  mbool : Bool → Nat
  mnum  : Num → Nat
  mstr  : List Unit16 → Nat
  mkey  : Key → Nat
  box   : Nat → Nat

variable {Num : Type} (M : Measure Num)

mutual
def m : Value Num → Nat
  | .null   => M.mnull
  | .bool b => M.mbool b
  | .num n  => M.mnum n
  | .str s  => M.mstr s
  | .arr vs => M.box (mL vs)
  | .obj ms => M.box (mO ms)
def mL : List (Value Num) → Nat
  | []      => M.e
  | v :: vs => M.op (m v) (mL vs)
def mO : List (Member Num) → Nat
  | []           => M.e
  | (k, v) :: ms => M.op (M.op (M.mkey k) (m v)) (mO ms)
end

theorem mO_insert (k : Key) (v : Value Num) :
    ∀ ms, mO M (insert (k, v) ms) = M.op (M.op (M.mkey k) (m M v)) (mO M ms)
  | []           => rfl
  | (j, w) :: ns => by
    cases h : leq k j with
    | true  => rw [insert_true (m := (k, v)) (n := (j, w)) h]; rfl
    | false =>
      rw [insert_false (m := (k, v)) (n := (j, w)) h]
      exact (congrArg (M.op (M.op (M.mkey j) (m M w))) (mO_insert k v ns)).trans
        (M.swap _ _ _)

theorem mO_isort : ∀ ms : List (Member Num), mO M (isort ms) = mO M ms
  | []           => rfl
  | (k, v) :: ms => (mO_insert M k v (isort ms)).trans
      (congrArg (M.op (M.op (M.mkey k) (m M v))) (mO_isort ms))

theorem op_congr {a b c d : Nat} (h : a = b) (g : c = d) : M.op a c = M.op b d := by
  rw [h, g]

mutual
/-- Row 21. -/
theorem canon_measure : ∀ v : Value Num, m M (canon v) = m M v
  | .null   => rfl
  | .bool _ => rfl
  | .num _  => rfl
  | .str _  => rfl
  | .arr vs => congrArg M.box (canonL_measure vs)
  | .obj ms => congrArg M.box ((mO_isort M (canonO ms)).trans (canonO_measure ms))
theorem canonL_measure : ∀ vs : List (Value Num), mL M (canonL vs) = mL M vs
  | []      => rfl
  | v :: vs => op_congr M (canon_measure v) (canonL_measure vs)
theorem canonO_measure : ∀ ms : List (Member Num), mO M (canonO ms) = mO M ms
  | []           => rfl
  | (_, v) :: ms => op_congr M (op_congr M rfl (canon_measure v)) (canonO_measure ms)
end

/-! ## Arithmetic -/

theorem add_swap (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc, Nat.add_comm a b, Nat.add_assoc]

def maxN : Nat → Nat → Nat
  | 0,     n     => n
  | a + 1, 0     => a + 1
  | a + 1, b + 1 => maxN a b + 1
theorem max_swap : ∀ a b c, maxN a (maxN b c) = maxN b (maxN a c)
  | 0,     0,     _     => rfl
  | 0,     _ + 1, 0     => rfl
  | 0,     _ + 1, _ + 1 => rfl
  | _ + 1, 0,     0     => rfl
  | _ + 1, 0,     _ + 1 => rfl
  | a + 1, b + 1, 0     => congrArg (· + 1) (by
      have h := max_swap a b 0
      cases a <;> cases b <;> exact h)
  | a + 1, b + 1, c + 1 => congrArg (· + 1) (max_swap a b c)

/-! ## The three R3 measures -/

def isHigh (u : Unit16) : Bool := Nat.ble 55296 u && Nat.ble u 56319
def isLow (u : Unit16) : Bool := Nat.ble 56320 u && Nat.ble u 57343

/-- UTF-8 length of a string given as UTF-16 code units. -/
def utf8 : List Unit16 → Nat
  | []           => 0
  | [u]          => match Nat.ble u 127 with
    | true  => 1
    | false => match Nat.ble u 2047 with
      | true  => 2
      | false => 3
  | u :: w :: us => match Nat.ble u 127 with
    | true  => 1 + utf8 (w :: us)
    | false => match Nat.ble u 2047 with
      | true  => 2 + utf8 (w :: us)
      | false => match isHigh u && isLow w with
        | true  => 4 + utf8 us
        | false => 3 + utf8 (w :: us)

def depthM : Measure Num where
  op := maxN
  e := 0
  swap := max_swap
  mnull := 0
  mbool := fun _ => 0
  mnum := fun _ => 0
  mstr := fun _ => 0
  mkey := fun _ => 0
  box := fun n => n + 1

def nodesM : Measure Num where
  op := fun a b => a + b
  e := 0
  swap := add_swap
  mnull := 1
  mbool := fun _ => 1
  mnum := fun _ => 1
  mstr := fun _ => 1
  mkey := fun _ => 0
  box := fun n => n + 1

def bytesM : Measure Num where
  op := fun a b => a + b
  e := 0
  swap := add_swap
  mnull := 0
  mbool := fun _ => 0
  mnum := fun _ => 0
  mstr := utf8
  mkey := utf8
  box := fun n => n

def depth (v : Value Num) : Nat := m depthM v
def nodes (v : Value Num) : Nat := m nodesM v
def bytes (v : Value Num) : Nat := m bytesM v

/-- Row 22. -/
theorem canon_depth (v : Value Num) : depth (canon v) = depth v := canon_measure depthM v
/-- Row 23. -/
theorem canon_nodes (v : Value Num) : nodes (canon v) = nodes v := canon_measure nodesM v
/-- Row 24. -/
theorem canon_bytes (v : Value Num) : bytes (canon v) = bytes v := canon_measure bytesM v

/-- Row 27. -/
theorem depth_scalar : depth (.null : Value Num) = 0 := rfl
/-- Row 28. -/
theorem depth_empty : depth (.arr [] : Value Num) = 1 := rfl
/-- Row 29. -/
theorem depth_leaf_free : depth (.arr [.null] : Value Num) = 1 := rfl
/-- Row 30. -/
theorem depth_nested : depth (.arr [.arr [.null]] : Value Num) = 2 := rfl
/-- Row 31. -/
theorem nodes_keys_excluded : nodes (.obj [([1, 2], .str [3, 4])] : Value Num) = 2 := rfl
/-- Row 32. -/
theorem bytes_keys_included : bytes (.obj [([65], .str [66, 67])] : Value Num) = 3 := rfl

/-! ## Budgets -/

structure Budget where
  maxDepth : Nat
  maxNodes : Nat
  maxBytes : Nat

inductive BudgetCode where
  | depthExceeded | nodesExceeded | bytesExceeded

def verdictOf (b : Budget) (d n s : Nat) : Option BudgetCode :=
  match Nat.ble d b.maxDepth with
  | true  => match Nat.ble n b.maxNodes with
    | true  => match Nat.ble s b.maxBytes with
      | true  => none
      | false => some .bytesExceeded
    | false => some .nodesExceeded
  | false => some .depthExceeded

def verdict (b : Budget) (v : Value Num) : Option BudgetCode :=
  verdictOf b (depth v) (nodes v) (bytes v)

def Within (b : Budget) (v : Value Num) : Prop := verdict b v = none

/-- Row 25. -/
theorem verdict_canon (b : Budget) (v : Value Num) : verdict b (canon v) = verdict b v := by
  show verdictOf b (depth (canon v)) (nodes (canon v)) (bytes (canon v)) = _
  rw [canon_depth, canon_nodes, canon_bytes]; rfl

/-- Row 26. -/
theorem within_canon (b : Budget) (v : Value Num) (w : Within b v) : Within b (canon v) :=
  (verdict_canon b v).trans w

end KyqMeasure
