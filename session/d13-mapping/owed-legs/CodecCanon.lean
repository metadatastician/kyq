-- SPDX-License-Identifier: MPL-2.0
/-
Lean leg (route: re-proved) of the canonical-form theorems of ruling D13,
THY-2 to THY-7: 20 of 20.  Core only; no axiom, not even propext.

Agda source of truth: CodecOrder, CodecValue, CodecUnique, CodecRecursive
(in metadatastician/kyq: KyqOrder, KyqValue, KyqUnique, KyqRecursive).
One file, because the gate builds no .olean to import.

Correspondence choices, for the §2.2 comparison:
* Set is Type for data and Prop for statements; ℕ is Nat; × and ⊎ on
  statements are ∧ and ∨; Σ on statements is ∃; ¬ and ⇔ are ¬ and ↔.
* `leq` keeps the three-way comparison `cmpN`; Agda's helper `leqStep` is the
  match inside `leq`.
* `z ∈ l` and the permutation relation are the core `List.Mem` and
  `List.Perm`; Agda defines its own, with the same constructors.
* `_~_`, `_~L_`, `AllIn` and `Match` are recursive functions into Set in Agda.
  Here they are mutual inductive propositions with one constructor for each
  inhabited clause.  A clause that gives ⊥ in Agda has no constructor.
* `NF`, `Sorted`, `WF` and `DistinctKeys` are recursive functions, as in Agda.
-/

namespace CodecCanon

/-! ## Member names: the RFC 8785 order on code units -/

abbrev Unit16 := Nat
abbrev Key := List Unit16

inductive Ord where
  | lt | eq | gt

def cmpN : Nat → Nat → Ord
  | 0,     0     => .eq
  | 0,     _ + 1 => .lt
  | _ + 1, 0     => .gt
  | a + 1, b + 1 => cmpN a b

def flipO : Ord → Ord
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

theorem cmpN_flip : ∀ a b, cmpN b a = flipO (cmpN a b)
  | 0,     0     => rfl
  | 0,     _ + 1 => rfl
  | _ + 1, 0     => rfl
  | a + 1, b + 1 => cmpN_flip a b

theorem cmpN_refl : ∀ a, cmpN a a = .eq
  | 0     => rfl
  | a + 1 => cmpN_refl a

theorem cmpN_eq : ∀ a b, cmpN a b = .eq → a = b
  | 0,     0,     _ => rfl
  | 0,     _ + 1, h => nomatch h
  | _ + 1, 0,     h => nomatch h
  | a + 1, b + 1, h => congrArg (· + 1) (cmpN_eq a b h)

theorem cmpN_lt_trans : ∀ a b c, cmpN a b = .lt → cmpN b c = .lt → cmpN a c = .lt
  | 0,     0,     _,     h, _ => nomatch h
  | 0,     _ + 1, 0,     _, h => nomatch h
  | 0,     _ + 1, _ + 1, _, _ => rfl
  | _ + 1, 0,     _,     h, _ => nomatch h
  | _ + 1, _ + 1, 0,     _, h => nomatch h
  | a + 1, b + 1, c + 1, p, q => cmpN_lt_trans a b c p q

def leq : Key → Key → Bool
  | [],      _       => true
  | _ :: _,  []      => false
  | a :: as, b :: bs =>
    match cmpN a b with
    | .lt => true
    | .gt => false
    | .eq => leq as bs

theorem leq_lt {a b as bs} (h : cmpN a b = .lt) : leq (a :: as) (b :: bs) = true := by
  show (match cmpN a b with | .lt => true | .gt => false | .eq => leq as bs) = _
  rw [h]
theorem leq_gt {a b as bs} (h : cmpN a b = .gt) : leq (a :: as) (b :: bs) = false := by
  show (match cmpN a b with | .lt => true | .gt => false | .eq => leq as bs) = _
  rw [h]
theorem leq_eq {a b as bs} (h : cmpN a b = .eq) : leq (a :: as) (b :: bs) = leq as bs := by
  show (match cmpN a b with | .lt => true | .gt => false | .eq => leq as bs) = _
  rw [h]

/-- Row 1, THY-2. -/
theorem leq_total : ∀ x y, leq x y = false → leq y x = true
  | [],      _,       h => nomatch h
  | _ :: _,  [],      _ => rfl
  | a :: as, b :: bs, h => by
    have f := cmpN_flip a b
    cases e : cmpN a b with
    | lt => rw [leq_lt e] at h; nomatch h
    | gt => rw [e] at f; exact leq_lt f
    | eq => rw [e] at f; rw [leq_eq e] at h; rw [leq_eq f]; exact leq_total as bs h

/-- Row 2, THY-2. -/
theorem leq_antisym : ∀ x y, leq x y = true → leq y x = true → x = y
  | [],      [],      _, _ => rfl
  | [],      _ :: _,  _, h => nomatch h
  | _ :: _,  [],      h, _ => nomatch h
  | a :: as, b :: bs, p, q => by
    have f := cmpN_flip a b
    cases e : cmpN a b with
    | lt => rw [e] at f; rw [leq_gt f] at q; nomatch q
    | gt => rw [leq_gt e] at p; nomatch p
    | eq =>
      rw [e] at f; rw [leq_eq e] at p; rw [leq_eq f] at q
      rw [cmpN_eq a b e, leq_antisym as bs p q]

/-- Row 3, THY-2. -/
theorem leq_trans : ∀ x y z, leq x y = true → leq y z = true → leq x z = true
  | [],      _,       _,       _, _ => rfl
  | _ :: _,  [],      _,       h, _ => nomatch h
  | _ :: _,  _ :: _,  [],      _, h => nomatch h
  | a :: as, b :: bs, c :: cs, p, q => by
    cases e1 : cmpN a b with
    | gt => rw [leq_gt e1] at p; nomatch p
    | lt =>
      cases e2 : cmpN b c with
      | gt => rw [leq_gt e2] at q; nomatch q
      | lt => exact leq_lt (cmpN_lt_trans a b c e1 e2)
      | eq => have := cmpN_eq b c e2; subst this; exact leq_lt e1
    | eq =>
      have := cmpN_eq a b e1; subst this
      cases e2 : cmpN a c with
      | gt => rw [leq_gt e2] at q; nomatch q
      | lt => exact leq_lt e2
      | eq =>
        rw [leq_eq e1] at p; rw [leq_eq e2] at q; rw [leq_eq e2]
        exact leq_trans as bs cs p q

/-! ## Values and canonicalisation, over any type of numbers -/

inductive Value (Num : Type) : Type where
  | null
  | bool (b : Bool)
  | num (n : Num)
  | str (s : List Unit16)
  | arr (vs : List (Value Num))
  | obj (ms : List (Key × Value Num))

abbrev Member (Num : Type) := Key × Value Num

variable {Num : Type}

theorem cons_congr {α : Type} {a b : α} {as bs : List α} (h : a = b) (t : as = bs) :
    a :: as = b :: bs := by rw [h, t]

def insert (m : Member Num) : List (Member Num) → List (Member Num)
  | []      => [m]
  | n :: ns =>
    match leq m.1 n.1 with
    | true  => m :: n :: ns
    | false => n :: insert m ns

def isort : List (Member Num) → List (Member Num)
  | []      => []
  | m :: ms => insert m (isort ms)

mutual
def canon : Value Num → Value Num
  | .null   => .null
  | .bool b => .bool b
  | .num n  => .num n
  | .str s  => .str s
  | .arr vs => .arr (canonL vs)
  | .obj ms => .obj (isort (canonO ms))
def canonL : List (Value Num) → List (Value Num)
  | []      => []
  | v :: vs => canon v :: canonL vs
def canonO : List (Member Num) → List (Member Num)
  | []           => []
  | (k, v) :: ms => (k, canon v) :: canonO ms
end

def Sorted : List (Member Num) → Prop
  | []           => True
  | [_]          => True
  | m :: n :: ns => leq m.1 n.1 = true ∧ Sorted (n :: ns)

mutual
def NF : Value Num → Prop
  | .null   => True
  | .bool _ => True
  | .num _  => True
  | .str _  => True
  | .arr vs => NFL vs
  | .obj ms => NFO ms ∧ Sorted ms
def NFL : List (Value Num) → Prop
  | []      => True
  | v :: vs => NF v ∧ NFL vs
def NFO : List (Member Num) → Prop
  | []           => True
  | (_, v) :: ms => NF v ∧ NFO ms
end

/-! ### Sorting -/

theorem insert_true {m n : Member Num} {ns} (h : leq m.1 n.1 = true) :
    insert m (n :: ns) = m :: n :: ns := by
  show (match leq m.1 n.1 with | true => _ | false => _) = _
  rw [h]
theorem insert_false {m n : Member Num} {ns} (h : leq m.1 n.1 = false) :
    insert m (n :: ns) = n :: insert m ns := by
  show (match leq m.1 n.1 with | true => _ | false => _) = _
  rw [h]

theorem sorted_tail (m : Member Num) : ∀ ms, Sorted (m :: ms) → Sorted ms
  | [],     _ => trivial
  | _ :: _, s => s.2

theorem insert_sorted (m : Member Num) : ∀ ms, Sorted ms → Sorted (insert m ms)
  | [],      _ => trivial
  | n :: ns, s => by
    cases e : leq m.1 n.1 with
    | true  => rw [insert_true e]; exact ⟨e, s⟩
    | false =>
      rw [insert_false e]
      have nm := leq_total _ _ e
      cases ns with
      | nil => exact ⟨nm, trivial⟩
      | cons p ps =>
        have r := insert_sorted m (p :: ps) s.2
        cases e2 : leq m.1 p.1 with
        | true  => rw [insert_true e2] at r ⊢; exact ⟨nm, r⟩
        | false => rw [insert_false e2] at r ⊢; exact ⟨s.1, r⟩

theorem isort_sorted : ∀ ms : List (Member Num), Sorted (isort ms)
  | []      => trivial
  | m :: ms => insert_sorted m (isort ms) (isort_sorted ms)

theorem insert_head (m : Member Num) : ∀ ms, Sorted (m :: ms) → insert m ms = m :: ms
  | [],     _ => rfl
  | _ :: _, s => insert_true s.1

theorem isort_fixed : ∀ ms : List (Member Num), Sorted ms → isort ms = ms
  | [],      _ => rfl
  | m :: ms, s =>
    (congrArg (insert m) (isort_fixed ms (sorted_tail m ms s))).trans (insert_head m ms s)

theorem insert_nfo (k : Key) (v : Value Num) :
    ∀ ms, NF v → NFO ms → NFO (insert (k, v) ms)
  | [],           nv, _ => ⟨nv, trivial⟩
  | (j, w) :: ns, nv, h => by
    cases e : leq k j with
    | true  => rw [insert_true (m := (k, v)) (n := (j, w)) e]; exact ⟨nv, h.1, h.2⟩
    | false =>
      rw [insert_false (m := (k, v)) (n := (j, w)) e]
      exact ⟨h.1, insert_nfo k v ns nv h.2⟩

theorem isort_nfo : ∀ ms : List (Member Num), NFO ms → NFO (isort ms)
  | [],           _ => trivial
  | (k, v) :: ms, h => insert_nfo k v (isort ms) h.1 (isort_nfo ms h.2)

/-! ### Normal forms -/

mutual
/-- Row 4, THY-3. -/
theorem canon_nf : ∀ v : Value Num, NF (canon v)
  | .null   => trivial
  | .bool _ => trivial
  | .num _  => trivial
  | .str _  => trivial
  | .arr vs => canonL_nf vs
  | .obj ms => ⟨isort_nfo (canonO ms) (canonO_nf ms), isort_sorted (canonO ms)⟩
theorem canonL_nf : ∀ vs : List (Value Num), NFL (canonL vs)
  | []      => trivial
  | v :: vs => ⟨canon_nf v, canonL_nf vs⟩
theorem canonO_nf : ∀ ms : List (Member Num), NFO (canonO ms)
  | []           => trivial
  | (_, v) :: ms => ⟨canon_nf v, canonO_nf ms⟩
end

mutual
/-- Row 5, THY-3. -/
theorem nf_fixed : ∀ v : Value Num, NF v → canon v = v
  | .null,   _ => rfl
  | .bool _, _ => rfl
  | .num _,  _ => rfl
  | .str _,  _ => rfl
  | .arr vs, h => congrArg Value.arr (nfl_fixed vs h)
  | .obj ms, h =>
    congrArg Value.obj ((congrArg isort (nfo_fixed ms h.1)).trans (isort_fixed ms h.2))
theorem nfl_fixed : ∀ vs : List (Value Num), NFL vs → canonL vs = vs
  | [],      _ => rfl
  | v :: vs, h => cons_congr (nf_fixed v h.1) (nfl_fixed vs h.2)
theorem nfo_fixed : ∀ ms : List (Member Num), NFO ms → canonO ms = ms
  | [],           _ => rfl
  | (k, v) :: ms, h =>
    cons_congr (congrArg (Prod.mk k) (nf_fixed v h.1)) (nfo_fixed ms h.2)
end

/-- Row 6, THY-3. -/
theorem canon_idem (v : Value Num) : canon (canon v) = canon v :=
  nf_fixed (canon v) (canon_nf v)

/-- `y` is the canonical form of some value. -/
def Fibre (y : Value Num) : Prop := ∃ x : Value Num, canon x = y

/-- Row 7, THY-4. -/
theorem nf_covered (v : Value Num) (h : NF v) : Fibre v := ⟨v, nf_fixed v h⟩

/-- Row 8, THY-4. -/
theorem image_nf (y : Value Num) : Fibre y → NF y
  | ⟨x, e⟩ => e ▸ canon_nf x

theorem insert_perm (m : Member Num) : ∀ ms, List.Perm (m :: ms) (insert m ms)
  | []      => List.Perm.cons m List.Perm.nil
  | n :: ns => by
    cases e : leq m.1 n.1 with
    | true  => rw [insert_true e]
    | false =>
      rw [insert_false e]
      exact List.Perm.trans (List.Perm.swap n m ns) (List.Perm.cons n (insert_perm m ns))

/-- Row 9, THY-4. -/
theorem isort_perm : ∀ ms : List (Member Num), List.Perm ms (isort ms)
  | []      => List.Perm.nil
  | m :: ms => List.Perm.trans (List.Perm.cons m (isort_perm ms)) (insert_perm m (isort ms))

/-- Row 10, THY-4. -/
theorem canon_not_id : ¬ (∀ v : Value Num, canon v = v) := fun h =>
  nomatch h (.obj [([1], .null), ([0], .null)])

/-! ## Uniqueness at one object level -/

def SameEl (xs ys : List (Member Num)) : Prop :=
  (∀ z, z ∈ xs → z ∈ ys) ∧ (∀ z, z ∈ ys → z ∈ xs)

/-- No member name is written twice (RFC 7493 §2.3). -/
def DistinctKeys : List (Member Num) → Prop
  | []      => True
  | m :: ms => (∀ n, n ∈ ms → n.1 = m.1 → False) ∧ DistinctKeys ms

theorem mem_insert_in (m : Member Num) :
    ∀ ms z, z ∈ insert m ms → z = m ∨ z ∈ ms
  | [],      _, .head _   => .inl rfl
  | [],      _, .tail _ h => nomatch h
  | n :: ns, z, h => by
    cases e : leq m.1 n.1 with
    | true =>
      rw [insert_true e] at h
      cases h with
      | head => exact .inl rfl
      | tail _ i => exact .inr i
    | false =>
      rw [insert_false e] at h
      cases h with
      | head => exact .inr (.head _)
      | tail _ i =>
        cases mem_insert_in m ns z i with
        | inl p => exact .inl p
        | inr q => exact .inr (.tail _ q)

theorem mem_insert_out (m : Member Num) :
    ∀ ms z, z = m ∨ z ∈ ms → z ∈ insert m ms
  | [],      _, .inl e => e ▸ .head _
  | [],      _, .inr h => nomatch h
  | n :: ns, z, h => by
    cases e : leq m.1 n.1 with
    | true =>
      rw [insert_true e]
      cases h with
      | inl p => exact p ▸ .head _
      | inr q => exact .tail _ q
    | false =>
      rw [insert_false e]
      cases h with
      | inl p => exact .tail _ (mem_insert_out m ns z (.inl p))
      | inr q =>
        cases q with
        | head => exact .head _
        | tail _ i => exact .tail _ (mem_insert_out m ns z (.inr i))

theorem mem_isort_in : ∀ (ms : List (Member Num)) z, z ∈ isort ms → z ∈ ms
  | [],      _, h => h
  | m :: ms, z, h =>
    match mem_insert_in m (isort ms) z h with
    | .inl e => e ▸ .head _
    | .inr i => .tail _ (mem_isort_in ms z i)

theorem mem_isort_out : ∀ (ms : List (Member Num)) z, z ∈ ms → z ∈ isort ms
  | m :: ms, _, .head _   => mem_insert_out m (isort ms) m (.inl rfl)
  | m :: ms, z, .tail _ i => mem_insert_out m (isort ms) z (.inr (mem_isort_out ms z i))

theorem dk_insert (m : Member Num) :
    ∀ ms, (∀ n, n ∈ ms → n.1 = m.1 → False) → DistinctKeys ms → DistinctKeys (insert m ms)
  | [],      c, _ => ⟨c, trivial⟩
  | n :: ns, c, d => by
    cases e : leq m.1 n.1 with
    | true  => rw [insert_true e]; exact ⟨c, d⟩
    | false =>
      rw [insert_false e]
      refine ⟨fun p i q => ?_, dk_insert m ns (fun p i => c p (.tail _ i)) d.2⟩
      cases mem_insert_in m ns p i with
      | inl h => subst h; exact c n (.head _) q.symm
      | inr j => exact d.1 p j q

theorem dk_isort : ∀ ms : List (Member Num), DistinctKeys ms → DistinctKeys (isort ms)
  | [],      _ => trivial
  | m :: ms, d =>
    dk_insert m (isort ms) (fun n i => d.1 n (mem_isort_in ms n i)) (dk_isort ms d.2)

theorem sorted_min (z : Member Num) :
    ∀ h t, Sorted (h :: t) → z ∈ t → leq h.1 z.1 = true
  | _, _ :: _,  s, .head _   => s.1
  | h, n :: ns, s, .tail _ i => leq_trans h.1 n.1 z.1 s.1 (sorted_min z n ns s.2 i)

/-- Row 11, THY-5. -/
theorem sorted_unique : ∀ s1 s2 : List (Member Num), Sorted s1 → Sorted s2 →
    DistinctKeys s1 → DistinctKeys s2 → SameEl s1 s2 → s1 = s2
  | [],       [],       _,  _,  _,  _,  _ => rfl
  | [],       h :: _,   _,  _,  _,  _,  e => nomatch e.2 h (.head _)
  | h :: _,   [],       _,  _,  _,  _,  e => nomatch e.1 h (.head _)
  | h1 :: t1, h2 :: t2, s1, s2, d1, d2, e => by
    have hh : h1 = h2 := by
      cases e.1 h1 (.head _) with
      | head => rfl
      | tail _ i =>
        cases e.2 h2 (.head _) with
        | head => rfl
        | tail _ j =>
          exact (d1.1 h2 j (leq_antisym _ _
            (sorted_min h2 h1 t1 s1 j) (sorted_min h1 h2 t2 s2 i)).symm).elim
    subst hh
    refine congrArg (List.cons h1) (sorted_unique t1 t2 (sorted_tail _ _ s1)
      (sorted_tail _ _ s2) d1.2 d2.2 ⟨fun z i => ?_, fun z i => ?_⟩)
    · cases e.1 z (.tail _ i) with
      | head => exact (d1.1 _ i rfl).elim
      | tail _ j => exact j
    · cases e.2 z (.tail _ i) with
      | head => exact (d2.1 _ i rfl).elim
      | tail _ j => exact j

/-- Row 12, THY-5. -/
theorem isort_unique (xs ys : List (Member Num)) (e : SameEl xs ys)
    (dx : DistinctKeys xs) (dy : DistinctKeys ys) : isort xs = isort ys :=
  sorted_unique _ _ (isort_sorted xs) (isort_sorted ys) (dk_isort xs dx) (dk_isort ys dy)
    ⟨fun z i => mem_isort_out ys z (e.1 z (mem_isort_in xs z i)),
     fun z i => mem_isort_out xs z (e.2 z (mem_isort_in ys z i))⟩

def dupA : List (Member Num) := [([0], .bool true), ([0], .bool false)]
def dupB : List (Member Num) := [([0], .bool false), ([0], .bool true)]

theorem dup_same : SameEl (dupA : List (Member Num)) dupB := by
  constructor
  · intro z h
    cases h with
    | head => exact .tail _ (.head _)
    | tail _ h => cases h with
      | head => exact .head _
      | tail _ h => nomatch h
  · intro z h
    cases h with
    | head => exact .tail _ (.head _)
    | tail _ h => cases h with
      | head => exact .head _
      | tail _ h => nomatch h

/-- Row 13, THY-5. -/
theorem no_unique_without_distinct :
    ¬ (∀ xs ys : List (Member Num), SameEl xs ys → isort xs = isort ys) := fun h =>
  nomatch h dupA dupB dup_same

/-! ## Order-insensitive equality at every depth -/

mutual
/-- Agda `_~_`: the same value up to member order. -/
inductive Sim : Value Num → Value Num → Prop
  | null : Sim .null .null
  | bool (b) : Sim (.bool b) (.bool b)
  | num (n) : Sim (.num n) (.num n)
  | str (s) : Sim (.str s) (.str s)
  | arr {vs ws} : SimL vs ws → Sim (.arr vs) (.arr ws)
  | obj {ms ns} : AllIn ms ns → AllIn ns ms → Sim (.obj ms) (.obj ns)
/-- Agda `_~L_`. -/
inductive SimL : List (Value Num) → List (Value Num) → Prop
  | nil : SimL [] []
  | cons {v w vs ws} : Sim v w → SimL vs ws → SimL (v :: vs) (w :: ws)
/-- Agda `AllIn`: every member of the first list matches one of the second. -/
inductive AllIn : List (Key × Value Num) → List (Key × Value Num) → Prop
  | nil {ns} : AllIn [] ns
  | cons {k v ms ns} : Match k v ns → AllIn ms ns → AllIn ((k, v) :: ms) ns
/-- Agda `Match`: some member has this name and a related value. -/
inductive Match : Key → Value Num → List (Key × Value Num) → Prop
  | here {k v w ns} : Sim v w → Match k v ((k, w) :: ns)
  | there {k v n ns} : Match k v ns → Match k v (n :: ns)
end

/-! ### The Agda clauses hold of the inductive relations

Agda defines `_~_`, `_~L_`, `AllIn` and `Match` by these equations.  Each is
proved here, so the change of style is checked and not only read.  The clauses
that Agda sends to ⊥ are the pairs of different constructors. -/

theorem sim_bool_iff {a b : Bool} : Sim (.bool a : Value Num) (.bool b) ↔ a = b :=
  ⟨fun h => match h with | .bool _ => rfl, fun e => e ▸ .bool a⟩
theorem sim_num_iff {a b : Num} : Sim (.num a) (.num b) ↔ a = b :=
  ⟨fun h => match h with | .num _ => rfl, fun e => e ▸ .num a⟩
theorem sim_str_iff {a b : List Unit16} : Sim (.str a : Value Num) (.str b) ↔ a = b :=
  ⟨fun h => match h with | .str _ => rfl, fun e => e ▸ .str a⟩
theorem sim_arr_iff {vs ws : List (Value Num)} : Sim (.arr vs) (.arr ws) ↔ SimL vs ws :=
  ⟨fun h => match h with | .arr l => l, .arr⟩
theorem sim_obj_iff {ms ns : List (Member Num)} :
    Sim (.obj ms) (.obj ns) ↔ AllIn ms ns ∧ AllIn ns ms :=
  ⟨fun h => match h with | .obj a b => ⟨a, b⟩, fun h => .obj h.1 h.2⟩
theorem simL_cons_iff {v w : Value Num} {vs ws} :
    SimL (v :: vs) (w :: ws) ↔ Sim v w ∧ SimL vs ws :=
  ⟨fun h => match h with | .cons a b => ⟨a, b⟩, fun h => .cons h.1 h.2⟩
theorem allin_cons_iff {k : Key} {v : Value Num} {ms ns} :
    AllIn ((k, v) :: ms) ns ↔ Match k v ns ∧ AllIn ms ns :=
  ⟨fun h => match h with | .cons a b => ⟨a, b⟩, fun h => .cons h.1 h.2⟩
theorem match_nil {k : Key} {v : Value Num} : ¬ Match k v [] := fun h => nomatch h
theorem match_cons_iff {k j : Key} {v w : Value Num} {ns} :
    Match k v ((j, w) :: ns) ↔ (k = j ∧ Sim v w) ∨ Match k v ns := by
  constructor
  · intro h
    cases h with
    | here r => exact .inl ⟨rfl, r⟩
    | there m => exact .inr m
  · intro h
    cases h with
    | inl p => exact p.1 ▸ .here p.2
    | inr m => exact .there m

/-- Which constructor a value has: related values have the same one. -/
def tag : Value Num → Nat
  | .null => 0 | .bool _ => 1 | .num _ => 2 | .str _ => 3 | .arr _ => 4 | .obj _ => 5
theorem sim_tag {v w : Value Num} (h : Sim v w) : tag v = tag w := by
  cases h <;> rfl

mutual
/-- Distinct member names at every depth. -/
def WF : Value Num → Prop
  | .null   => True
  | .bool _ => True
  | .num _  => True
  | .str _  => True
  | .arr vs => WFL vs
  | .obj ms => DistinctKeys ms ∧ WFO ms
def WFL : List (Value Num) → Prop
  | []      => True
  | v :: vs => WF v ∧ WFL vs
def WFO : List (Member Num) → Prop
  | []           => True
  | (_, v) :: ms => WF v ∧ WFO ms
end

theorem match_of_mem {k : Key} {v w : Value Num} (r : Sim v w) :
    ∀ {ns}, (k, w) ∈ ns → Match k v ns
  | _ :: _, .head _   => .here r
  | _ :: _, .tail _ i => .there (match_of_mem r i)

theorem allin_of : ∀ (ms : List (Member Num)) {ns},
    (∀ k v, (k, v) ∈ ms → Match k v ns) → AllIn ms ns
  | [],           _, _ => .nil
  | (k, v) :: ms, _, h =>
    .cons (h k v (.head _)) (allin_of ms fun j w i => h j w (.tail _ i))

/-! ### canon keeps well-formedness -/

theorem mem_canonO : ∀ (ms : List (Member Num)) z, z ∈ canonO ms →
    ∃ v, (z.1, v) ∈ ms ∧ z.2 = canon v
  | (_, v) :: _,  _, .head _   => ⟨v, .head _, rfl⟩
  | (_, _) :: ms, z, .tail _ i =>
    match mem_canonO ms z i with
    | ⟨v, j, e⟩ => ⟨v, .tail _ j, e⟩

theorem canonO_mem {k : Key} {v : Value Num} :
    ∀ {ms}, (k, v) ∈ ms → (k, canon v) ∈ canonO ms
  | (_, _) :: _, .head _   => .head _
  | (_, _) :: _, .tail _ i => .tail _ (canonO_mem i)

theorem dk_canonO : ∀ ms : List (Member Num), DistinctKeys ms → DistinctKeys (canonO ms)
  | [],           _ => trivial
  | (_, _) :: ms, d =>
    ⟨fun n i e => match mem_canonO ms n i with
      | ⟨v, j, _⟩ => d.1 (n.1, v) j e, dk_canonO ms d.2⟩

theorem wfo_insert (k : Key) (v : Value Num) :
    ∀ ms, WF v → WFO ms → WFO (insert (k, v) ms)
  | [],           wv, _ => ⟨wv, trivial⟩
  | (j, w) :: ns, wv, h => by
    cases e : leq k j with
    | true  => rw [insert_true (m := (k, v)) (n := (j, w)) e]; exact ⟨wv, h.1, h.2⟩
    | false =>
      rw [insert_false (m := (k, v)) (n := (j, w)) e]
      exact ⟨h.1, wfo_insert k v ns wv h.2⟩

theorem wfo_isort : ∀ ms : List (Member Num), WFO ms → WFO (isort ms)
  | [],           _ => trivial
  | (k, v) :: ms, h => wfo_insert k v (isort ms) h.1 (wfo_isort ms h.2)

mutual
/-- Row 17, THY-7. -/
theorem canon_wf : ∀ v : Value Num, WF v → WF (canon v)
  | .null,   _ => trivial
  | .bool _, _ => trivial
  | .num _,  _ => trivial
  | .str _,  _ => trivial
  | .arr vs, h => canonL_wf vs h
  | .obj ms, h =>
    ⟨dk_isort _ (dk_canonO ms h.1), wfo_isort _ (canonO_wf ms h.2)⟩
theorem canonL_wf : ∀ vs : List (Value Num), WFL vs → WFL (canonL vs)
  | [],      _ => trivial
  | v :: vs, h => ⟨canon_wf v h.1, canonL_wf vs h.2⟩
theorem canonO_wf : ∀ ms : List (Member Num), WFO ms → WFO (canonO ms)
  | [],           _ => trivial
  | (_, v) :: ms, h => ⟨canon_wf v h.1, canonO_wf ms h.2⟩
end

/-! ### Related well-formed values canonicalise equally -/

/-- Row 14, THY-6. -/
theorem canon_resp (v w : Value Num) (wv : WF v) (ww : WF w) (r : Sim v w) :
    canon v = canon w :=
  Sim.rec
    (motive_1 := fun v w _ => WF v → WF w → canon v = canon w)
    (motive_2 := fun vs ws _ => WFL vs → WFL ws → canonL vs = canonL ws)
    (motive_3 := fun ms ns _ => WFO ms → WFO ns → ∀ z, z ∈ canonO ms → z ∈ canonO ns)
    (motive_4 := fun k v ns _ => WF v → WFO ns → (k, canon v) ∈ canonO ns)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ ih a b => congrArg Value.arr (ih a b))
    (fun _ _ iha ihb a b => congrArg Value.obj
      (isort_unique _ _ ⟨iha a.2 b.2, ihb b.2 a.2⟩ (dk_canonO _ a.1) (dk_canonO _ b.1)))
    (fun _ _ => rfl)
    (fun _ _ ih ihs a b => cons_congr (ih a.1 b.1) (ihs a.2 b.2))
    (fun _ _ _ h => nomatch h)
    (fun _ _ ihm iha a b z h => by
      cases h with
      | head => exact ihm a.1 b
      | tail _ i => exact iha a.2 b z i)
    (fun _ ih a b => ih a b.1 ▸ .head _)
    (fun _ ih a b => .tail _ (ih a b.2))
    r wv ww

/-- Row 16, THY-6. -/
theorem nf_unique (v w : Value Num) (wv : WF v) (ww : WF w) (nv : NF v) (nw : NF w)
    (r : Sim v w) : v = w :=
  (nf_fixed v nv).symm.trans ((canon_resp v w wv ww r).trans (nf_fixed w nw))

/-! ### `Sim` is symmetric and transitive -/

theorem sim_symm {v w : Value Num} (r : Sim v w) : Sim w v :=
  Sim.rec
    (motive_1 := fun v w _ => Sim w v)
    (motive_2 := fun vs ws _ => SimL ws vs)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ _ => True)
    .null .bool .num .str
    (fun _ ih => .arr ih) (fun a b _ _ => .obj b a)
    .nil (fun _ _ ih ihs => .cons ih ihs)
    trivial (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) r

/-- What transitivity needs of a related pair: it composes on both sides. -/
def Comp (v w : Value Num) : Prop :=
  (∀ u, Sim w u → Sim v u) ∧ (∀ u, Sim u v → Sim u w)

theorem allin_mem {ms ns : List (Member Num)} (a : AllIn ms ns) {k v} (i : (k, v) ∈ ms) :
    Match k v ns := by
  induction ms with
  | nil => nomatch i
  | cons m ms ih =>
    cases a with
    | cons h t =>
      cases i with
      | head => exact h
      | tail _ j => exact ih t j

theorem match_mem {k : Key} {v : Value Num} :
    ∀ {ns}, Match k v ns → ∃ w, (k, w) ∈ ns ∧ Sim v w
  | _ :: _, .here r  => ⟨_, .head _, r⟩
  | _ :: _, .there m => match match_mem m with
    | ⟨w, i, r⟩ => ⟨w, .tail _ i, r⟩

theorem sim_comp {v w : Value Num} (r : Sim v w) : Comp v w :=
  Sim.rec
    (motive_1 := fun v w _ => Comp v w)
    (motive_2 := fun vs ws _ =>
      (∀ us, SimL ws us → SimL vs us) ∧ (∀ us, SimL us vs → SimL us ws))
    (motive_3 := fun ms ns _ => ∀ k v, (k, v) ∈ ms → ∃ w, (k, w) ∈ ns ∧ Comp v w)
    (motive_4 := fun k v ns _ => ∃ w, (k, w) ∈ ns ∧ Comp v w)
    ⟨fun _ h => h, fun _ h => h⟩ (fun _ => ⟨fun _ h => h, fun _ h => h⟩)
    (fun _ => ⟨fun _ h => h, fun _ h => h⟩) (fun _ => ⟨fun _ h => h, fun _ h => h⟩)
    (fun _ ih => ⟨fun _ h => match h with | .arr l => .arr (ih.1 _ l),
                  fun _ h => match h with | .arr l => .arr (ih.2 _ l)⟩)
    (fun {ms ns} _ _ iha ihb =>
      ⟨fun _ h => match h with
        | .obj a b => .obj
          (allin_of ms fun k _ i => match iha k _ i with
            | ⟨_, j, c⟩ => match match_mem (allin_mem a j) with
              | ⟨_, l, s⟩ => match_of_mem (c.1 _ s) l)
          (allin_of _ fun k _ i => match match_mem (allin_mem b i) with
            | ⟨_, j, s⟩ => match ihb k _ j with
              | ⟨_, l, c⟩ => match_of_mem (c.2 _ s) l),
       fun _ h => match h with
        | .obj a b => .obj
          (allin_of _ fun k _ i => match match_mem (allin_mem a i) with
            | ⟨_, j, s⟩ => match iha k _ j with
              | ⟨_, l, c⟩ => match_of_mem (c.2 _ s) l)
          (allin_of ns fun k _ i => match ihb k _ i with
            | ⟨_, j, c⟩ => match match_mem (allin_mem b j) with
              | ⟨_, l, s⟩ => match_of_mem (c.1 _ s) l)⟩)
    ⟨fun _ h => h, fun _ h => h⟩
    (fun _ _ ih ihs =>
      ⟨fun _ h => match h with | .cons a b => .cons (ih.1 _ a) (ihs.1 _ b),
       fun _ h => match h with | .cons a b => .cons (ih.2 _ a) (ihs.2 _ b)⟩)
    (fun _ _ h => nomatch h)
    (fun _ _ ihm iha _ _ h => match h with
      | .head _ => ihm
      | .tail _ i => iha _ _ i)
    (fun _ ih => ⟨_, .head _, ih⟩)
    (fun _ ih => match ih with | ⟨w, i, c⟩ => ⟨w, .tail _ i, c⟩)
    r

theorem sim_trans {u v w : Value Num} (p : Sim u v) (q : Sim v w) : Sim u w :=
  (sim_comp p).1 w q

/-! ### The kernel of canon -/

mutual
/-- Row 18, THY-7 (Agda `~-canon`). -/
theorem sim_canon : ∀ v : Value Num, Sim v (canon v)
  | .null   => .null
  | .bool b => .bool b
  | .num n  => .num n
  | .str s  => .str s
  | .arr vs => .arr (simL_canon vs)
  | .obj ms => .obj
      (allin_of ms fun _ v i =>
        match_of_mem (simO_canon ms _ v i) (mem_isort_out _ _ (canonO_mem i)))
      (allin_of _ fun k w i =>
        match mem_canonO ms (k, w) (mem_isort_in _ _ i) with
        | ⟨v, j, e⟩ => match_of_mem
          (show Sim w v from (show w = canon v from e) ▸ sim_symm (simO_canon ms k v j)) j)
theorem simL_canon : ∀ vs : List (Value Num), SimL vs (canonL vs)
  | []      => .nil
  | v :: vs => .cons (sim_canon v) (simL_canon vs)
theorem simO_canon : ∀ (ms : List (Member Num)) k v, (k, v) ∈ ms → Sim v (canon v)
  | (_, v) :: _,  _, _, .head _   => sim_canon v
  | (_, _) :: ms, k, v, .tail _ i => simO_canon ms k v i
end

/-- Row 19, THY-7. -/
theorem ker_sound (v w : Value Num) (e : canon v = canon w) : Sim v w :=
  sim_trans (e ▸ sim_canon v) (sim_symm (sim_canon w))

/-- Row 20, THY-7. -/
theorem ker_canon (v w : Value Num) (wv : WF v) (ww : WF w) :
    canon v = canon w ↔ Sim v w :=
  ⟨ker_sound v w, canon_resp v w wv ww⟩

theorem dup_sim : Sim (.obj (dupA : List (Member Num))) (.obj dupB) :=
  .obj (.cons (.there (.here (.bool _))) (.cons (.here (.bool _)) .nil))
       (.cons (.there (.here (.bool _))) (.cons (.here (.bool _)) .nil))

/-- Row 15, THY-7. -/
theorem canon_resp_needs_wf :
    ¬ (∀ v w : Value Num, Sim v w → canon v = canon w) := fun h =>
  nomatch h _ _ dup_sim

end CodecCanon
