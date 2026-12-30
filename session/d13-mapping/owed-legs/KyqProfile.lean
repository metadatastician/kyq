-- SPDX-License-Identifier: MPL-2.0
/-
Lean leg (route: re-proved) of KyqProfile.agda, rows 71 to 93 of the spine
census: 23 of 23.  No axiom.  Imports CodecCanon, KyqCodec and KyqModel.

Correspondence choices: Agda's modules `Profile` and `Lift` are functions of
a `NumIface`, and `Gate` of a decidable equality on numerals; ≤ᵇ is
`Nat.ble`; if_then_else_ is a match on Bool.  No catch-all patterns: Lean
compiles them with propext.
-/
import CodecCanon
import KyqCodec
import KyqModel

namespace KyqProfile
open CodecCanon Laws
open KyqModel (and_l and_r and_i)

structure NumIface : Type 1 where
  Num      : Type
  Tok      : Type
  val      : Tok → Option Num
  intForm  : Tok → Bool
  safe     : Num → Bool
  show_    : Num → Tok
  show_val : ∀ n, val (show_ n) = some n

section Profile
variable (I : NumIface)

def gate {A : Type} : Bool → A → Option A
  | true,  _ => none
  | false, n => some n

def readFrom (t : I.Tok) : Option I.Num → Option I.Num
  | none   => none
  | some n => gate (I.intForm t && !I.safe n) n

def readP (t : I.Tok) : Option I.Num := readFrom I t (I.val t)

def DomOld (n : I.Num) : Prop := ∃ t, readP I t = some n
def DomR3 (n : I.Num) : Prop :=
  DomOld I n ∧ (I.intForm (I.show_ n) = true → I.safe n = true)
def RT (Dom : I.Num → Prop) : Prop := ∀ n, Dom n → readP I (I.show_ n) = some n
def Hole (n : I.Num) : Prop :=
  DomOld I n ∧ I.intForm (I.show_ n) = true ∧ I.safe n = false

theorem readP_show (n : I.Num) :
    readP I (I.show_ n) = gate (I.intForm (I.show_ n) && !I.safe n) n :=
  congrArg (readFrom I (I.show_ n)) (I.show_val n)

theorem hole_refused (n : I.Num) (h : Hole I n) : readP I (I.show_ n) = none := by
  rw [readP_show, h.2.1, h.2.2]; rfl

/-- Row 71. -/
theorem hole_breaks_rt (n : I.Num) (h : Hole I n) : ¬ RT I (DomOld I) := fun rt =>
  nomatch (hole_refused I n h).symm.trans (rt n h.1)

theorem r3_gate (n : I.Num) (r : I.intForm (I.show_ n) = true → I.safe n = true) :
    gate (I.intForm (I.show_ n) && !I.safe n) n = some n := by
  cases e : I.intForm (I.show_ n) with
  | false => rfl
  | true  => rw [r e]; rfl

/-- Row 72. -/
theorem r3_rt : RT I (DomR3 I) := fun n d => (readP_show I n).trans (r3_gate I n d.2)

/-- Row 73. -/
theorem r3_excludes_hole (n : I.Num) (h : Hole I n) : ¬ DomR3 I n := fun d =>
  Bool.noConfusion ((d.2 h.2.1).symm.trans h.2.2)

/-- Row 74. -/
theorem r3_maximal (n : I.Num) (d : DomOld I n) (e : readP I (I.show_ n) = some n) :
    DomR3 I n := by
  refine ⟨d, fun i => ?_⟩
  cases s : I.safe n with
  | true  => rfl
  | false => exact nomatch (hole_refused I n ⟨d, i, s⟩).symm.trans e

def domR3B (n : I.Num) : Bool :=
  match I.intForm (I.show_ n) with
  | true  => I.safe n
  | false => true

theorem r3_of (n : I.Num) (ok : domR3B I n = true)
    (i : I.intForm (I.show_ n) = true) : I.safe n = true := by
  have h : (match I.intForm (I.show_ n) with | true => I.safe n | false => true) = true := ok
  rw [i] at h; exact h

/-- Row 77. -/
theorem domR3B_sound (n : I.Num) (ok : domR3B I n = true) : DomR3 I n :=
  ⟨⟨I.show_ n, (readP_show I n).trans (r3_gate I n (r3_of I n ok))⟩, r3_of I n ok⟩

/-- Row 78. -/
theorem domR3B_complete (n : I.Num) (d : DomR3 I n) : domR3B I n = true := by
  show (match I.intForm (I.show_ n) with | true => I.safe n | false => true) = true
  cases e : I.intForm (I.show_ n) with
  | false => rfl
  | true  => exact d.2 e
end Profile

/-! ## The toy interface, in which the hole exists -/

inductive Numeral where
  | intTok (n : Nat)
  | expTok (n : Nat)

def toyVal : Numeral → Option Nat
  | .intTok n => some n
  | .expTok n => some n
def toyIntForm : Numeral → Bool
  | .intTok _ => true
  | .expTok _ => false
def toy : NumIface where
  Num := Nat
  Tok := Numeral
  val := toyVal
  intForm := toyIntForm
  safe := fun n => Nat.ble n 3
  show_ := .intTok
  show_val := fun _ => rfl

theorem toy_hole : Hole toy (4 : Nat) := ⟨⟨Numeral.expTok 4, rfl⟩, rfl, rfl⟩
/-- Row 75. -/
theorem toy_old_not_closed : ¬ RT toy (DomOld toy) := hole_breaks_rt toy (4 : Nat) toy_hole
/-- Row 76. -/
theorem toy_r3_closed : RT toy (DomR3 toy) := r3_rt toy

/-! ## Decidable equality of value trees -/

def eqN : Nat → Nat → Bool
  | 0,     0     => true
  | 0,     _ + 1 => false
  | _ + 1, 0     => false
  | a + 1, b + 1 => eqN a b
theorem eqN_sound : ∀ a b, eqN a b = true → a = b
  | 0,     0,     _ => rfl
  | 0,     _ + 1, h => Bool.noConfusion h
  | _ + 1, 0,     h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (eqN_sound a b h)
theorem eqN_refl : ∀ a, eqN a a = true
  | 0     => rfl
  | a + 1 => eqN_refl a

def eqBool : Bool → Bool → Bool
  | true,  true  => true
  | false, false => true
  | true,  false => false
  | false, true  => false
theorem eqBool_sound : ∀ a b, eqBool a b = true → a = b
  | true,  true,  _ => rfl
  | false, false, _ => rfl
  | true,  false, h => Bool.noConfusion h
  | false, true,  h => Bool.noConfusion h
theorem eqBool_refl : ∀ a, eqBool a a = true
  | true  => rfl
  | false => rfl

def eqKey : List Nat → List Nat → Bool
  | [],      []      => true
  | a :: as, b :: bs => eqN a b && eqKey as bs
  | [],      _ :: _  => false
  | _ :: _,  []      => false
theorem eqKey_sound : ∀ a b, eqKey a b = true → a = b
  | [],      [],      _ => rfl
  | a :: as, b :: bs, h => cons_congr (eqN_sound a b (and_l h)) (eqKey_sound as bs (and_r h))
  | [],      _ :: _,  h => Bool.noConfusion h
  | _ :: _,  [],      h => Bool.noConfusion h
theorem eqKey_refl : ∀ a, eqKey a a = true
  | []      => rfl
  | a :: as => and_i (eqN_refl a) (eqKey_refl as)

section ValueEq
set_option linter.unusedSectionVars false -- it misreads a mutual block
variable {A : Type} (eqA : A → A → Bool)

mutual
def eqV : Value A → Value A → Bool
  | .null, .null => true
  | .null, .bool _ => false
  | .null, .num _ => false
  | .null, .str _ => false
  | .null, .arr _ => false
  | .null, .obj _ => false
  | .bool _, .null => false
  | .bool a, .bool b => eqBool a b
  | .bool _, .num _ => false
  | .bool _, .str _ => false
  | .bool _, .arr _ => false
  | .bool _, .obj _ => false
  | .num _, .null => false
  | .num _, .bool _ => false
  | .num a, .num b => eqA a b
  | .num _, .str _ => false
  | .num _, .arr _ => false
  | .num _, .obj _ => false
  | .str _, .null => false
  | .str _, .bool _ => false
  | .str _, .num _ => false
  | .str a, .str b => eqKey a b
  | .str _, .arr _ => false
  | .str _, .obj _ => false
  | .arr _, .null => false
  | .arr _, .bool _ => false
  | .arr _, .num _ => false
  | .arr _, .str _ => false
  | .arr a, .arr b => eqL a b
  | .arr _, .obj _ => false
  | .obj _, .null => false
  | .obj _, .bool _ => false
  | .obj _, .num _ => false
  | .obj _, .str _ => false
  | .obj _, .arr _ => false
  | .obj a, .obj b => eqO a b
def eqL : List (Value A) → List (Value A) → Bool
  | [],      []      => true
  | v :: vs, w :: ws => eqV v w && eqL vs ws
  | [],      _ :: _  => false
  | _ :: _,  []      => false
def eqO : List (Key × Value A) → List (Key × Value A) → Bool
  | [],           []           => true
  | (k, v) :: ms, (j, w) :: ns => eqKey k j && (eqV v w && eqO ms ns)
  | [],           _ :: _       => false
  | (_, _) :: _,  []           => false
end

variable (snd : ∀ a b, eqA a b = true → a = b)
include snd
mutual
theorem eqV_sound : ∀ v w : Value A, eqV eqA v w = true → v = w
  | .null, .null, _ => rfl
  | .null, .bool _, h => Bool.noConfusion h
  | .null, .num _, h => Bool.noConfusion h
  | .null, .str _, h => Bool.noConfusion h
  | .null, .arr _, h => Bool.noConfusion h
  | .null, .obj _, h => Bool.noConfusion h
  | .bool _, .null, h => Bool.noConfusion h
  | .bool a, .bool b, h => congrArg Value.bool (eqBool_sound a b h)
  | .bool _, .num _, h => Bool.noConfusion h
  | .bool _, .str _, h => Bool.noConfusion h
  | .bool _, .arr _, h => Bool.noConfusion h
  | .bool _, .obj _, h => Bool.noConfusion h
  | .num _, .null, h => Bool.noConfusion h
  | .num _, .bool _, h => Bool.noConfusion h
  | .num a, .num b, h => congrArg Value.num (snd a b h)
  | .num _, .str _, h => Bool.noConfusion h
  | .num _, .arr _, h => Bool.noConfusion h
  | .num _, .obj _, h => Bool.noConfusion h
  | .str _, .null, h => Bool.noConfusion h
  | .str _, .bool _, h => Bool.noConfusion h
  | .str _, .num _, h => Bool.noConfusion h
  | .str a, .str b, h => congrArg Value.str (eqKey_sound a b h)
  | .str _, .arr _, h => Bool.noConfusion h
  | .str _, .obj _, h => Bool.noConfusion h
  | .arr _, .null, h => Bool.noConfusion h
  | .arr _, .bool _, h => Bool.noConfusion h
  | .arr _, .num _, h => Bool.noConfusion h
  | .arr _, .str _, h => Bool.noConfusion h
  | .arr a, .arr b, h => congrArg Value.arr (eqL_sound a b h)
  | .arr _, .obj _, h => Bool.noConfusion h
  | .obj _, .null, h => Bool.noConfusion h
  | .obj _, .bool _, h => Bool.noConfusion h
  | .obj _, .num _, h => Bool.noConfusion h
  | .obj _, .str _, h => Bool.noConfusion h
  | .obj _, .arr _, h => Bool.noConfusion h
  | .obj a, .obj b, h => congrArg Value.obj (eqO_sound a b h)
theorem eqL_sound : ∀ vs ws : List (Value A), eqL eqA vs ws = true → vs = ws
  | [],      [],      _ => rfl
  | v :: vs, w :: ws, h => cons_congr (eqV_sound v w (and_l h)) (eqL_sound vs ws (and_r h))
  | [],      _ :: _,  h => Bool.noConfusion h
  | _ :: _,  [],      h => Bool.noConfusion h
theorem eqO_sound : ∀ ms ns : List (Key × Value A), eqO eqA ms ns = true → ms = ns
  | [],           [],           _ => rfl
  | (k, v) :: ms, (j, w) :: ns, h => by
    rw [eqKey_sound k j (and_l h), eqV_sound v w (and_l (and_r h)),
      eqO_sound ms ns (and_r (and_r h))]
  | [],           _ :: _,       h => Bool.noConfusion h
  | (_, _) :: _,  [],           h => Bool.noConfusion h
end
omit snd

variable (rfl_ : ∀ a, eqA a a = true)
include rfl_
mutual
theorem eqV_refl : ∀ v : Value A, eqV eqA v v = true
  | .null   => rfl
  | .bool a => eqBool_refl a
  | .num a  => rfl_ a
  | .str s  => eqKey_refl s
  | .arr vs => eqL_refl vs
  | .obj ms => eqO_refl ms
theorem eqL_refl : ∀ vs : List (Value A), eqL eqA vs vs = true
  | []      => rfl
  | v :: vs => and_i (eqV_refl v) (eqL_refl vs)
theorem eqO_refl : ∀ ms : List (Key × Value A), eqO eqA ms ms = true
  | []           => rfl
  | (k, v) :: ms => and_i (eqKey_refl k) (and_i (eqV_refl v) (eqO_refl ms))
end
end ValueEq

/-! ## Lifting to value trees -/

def omap {A B : Type} (f : A → B) : Option A → Option B
  | none   => none
  | some a => some (f a)
def ap2 {A B C : Type} (f : A → B → C) : Option A → Option B → Option C
  | some a, some b => some (f a b)
  | none,   _      => none
  | some _, none   => none

section Lift
variable (I : NumIface)

mutual
def printV : Value I.Num → Value I.Tok
  | .null   => .null
  | .bool b => .bool b
  | .num n  => .num (I.show_ n)
  | .str s  => .str s
  | .arr vs => .arr (printL vs)
  | .obj ms => .obj (printO ms)
def printL : List (Value I.Num) → List (Value I.Tok)
  | []      => []
  | v :: vs => printV v :: printL vs
def printO : List (Key × Value I.Num) → List (Key × Value I.Tok)
  | []           => []
  | (k, v) :: ms => (k, printV v) :: printO ms
end

mutual
def parseV : Value I.Tok → Option (Value I.Num)
  | .null   => some .null
  | .bool b => some (.bool b)
  | .num t  => omap .num (readP I t)
  | .str s  => some (.str s)
  | .arr vs => omap .arr (parseL vs)
  | .obj ms => omap .obj (parseO ms)
def parseL : List (Value I.Tok) → Option (List (Value I.Num))
  | []      => some []
  | v :: vs => ap2 List.cons (parseV v) (parseL vs)
def parseO : List (Key × Value I.Tok) → Option (List (Key × Value I.Num))
  | []           => some []
  | (k, v) :: ms => ap2 (fun w ws => (k, w) :: ws) (parseV v) (parseO ms)
end

section AllNum
variable {I} (P : I.Num → Prop)
mutual
def AllNum : Value I.Num → Prop
  | .null   => True
  | .bool _ => True
  | .num n  => P n
  | .str _  => True
  | .arr vs => AllNumL vs
  | .obj ms => AllNumO ms
def AllNumL : List (Value I.Num) → Prop
  | []      => True
  | v :: vs => AllNum v ∧ AllNumL vs
def AllNumO : List (Key × Value I.Num) → Prop
  | []           => True
  | (_, v) :: ms => AllNum v ∧ AllNumO ms
end

theorem allnum_insert (k : Key) (v : Value I.Num) :
    ∀ ms, AllNum P v → AllNumO P ms → AllNumO P (insert (k, v) ms)
  | [],           a, _ => ⟨a, trivial⟩
  | (j, w) :: ns, a, h => by
    cases e : leq k j with
    | true  => rw [insert_true (m := (k, v)) (n := (j, w)) e]; exact ⟨a, h.1, h.2⟩
    | false =>
      rw [insert_false (m := (k, v)) (n := (j, w)) e]
      exact ⟨h.1, allnum_insert k v ns a h.2⟩
theorem allnum_isort : ∀ ms : List (Key × Value I.Num), AllNumO P ms → AllNumO P (isort ms)
  | [],           _ => trivial
  | (k, v) :: ms, h => allnum_insert P k v (isort ms) h.1 (allnum_isort ms h.2)

mutual
/-- Row 81. -/
theorem allnum_canon : ∀ v : Value I.Num, AllNum P v → AllNum P (canon v)
  | .null,   _ => trivial
  | .bool _, _ => trivial
  | .num _,  a => a
  | .str _,  _ => trivial
  | .arr vs, a => allnumL_canon vs a
  | .obj ms, a => allnum_isort P (canonO ms) (allnumO_canon ms a)
theorem allnumL_canon : ∀ vs : List (Value I.Num), AllNumL P vs → AllNumL P (canonL vs)
  | [],      _ => trivial
  | v :: vs, h => ⟨allnum_canon v h.1, allnumL_canon vs h.2⟩
theorem allnumO_canon : ∀ ms : List (Key × Value I.Num), AllNumO P ms → AllNumO P (canonO ms)
  | [],           _ => trivial
  | (_, v) :: ms, h => ⟨allnum_canon v h.1, allnumO_canon ms h.2⟩
end
end AllNum

mutual
/-- Row 79. -/
theorem value_rt : ∀ v : Value I.Num, AllNum (DomR3 I) v → parseV I (printV I v) = some v
  | .null,   _ => rfl
  | .bool _, _ => rfl
  | .num n,  d => congrArg (omap Value.num) (r3_rt I n d)
  | .str _,  _ => rfl
  | .arr vs, d => congrArg (omap Value.arr) (valueL_rt vs d)
  | .obj ms, d => congrArg (omap Value.obj) (valueO_rt ms d)
theorem valueL_rt : ∀ vs : List (Value I.Num), AllNumL (DomR3 I) vs →
    parseL I (printL I vs) = some vs
  | [],      _ => rfl
  | v :: vs, d => by
    show ap2 List.cons (parseV I (printV I v)) (parseL I (printL I vs)) = _
    rw [value_rt v d.1, valueL_rt vs d.2]; rfl
theorem valueO_rt : ∀ ms : List (Key × Value I.Num), AllNumO (DomR3 I) ms →
    parseO I (printO I ms) = some ms
  | [],           _ => rfl
  | (k, v) :: ms, d => by
    show ap2 (fun w ws => (k, w) :: ws) (parseV I (printV I v)) (parseO I (printO I ms)) = _
    rw [value_rt v d.1, valueO_rt ms d.2]; rfl
end

theorem parse_hole (n : I.Num) (h : Hole I n) : parseV I (printV I (.num n)) = none :=
  congrArg (omap Value.num) (hole_refused I n h)

/-- Row 80. -/
theorem value_rt_old_fails (n : I.Num) (h : Hole I n) :
    ¬ (∀ v : Value I.Num, AllNum (DomOld I) v → parseV I (printV I v) = some v) := fun rt =>
  nomatch (parse_hole I n h).symm.trans (rt (.num n) h.1)

mutual
def allB : Value I.Num → Bool
  | .null   => true
  | .bool _ => true
  | .num n  => domR3B I n
  | .str _  => true
  | .arr vs => allBL vs
  | .obj ms => allBO ms
def allBL : List (Value I.Num) → Bool
  | []      => true
  | v :: vs => allB v && allBL vs
def allBO : List (Key × Value I.Num) → Bool
  | []           => true
  | (_, v) :: ms => allB v && allBO ms
end

mutual
/-- Row 85. -/
theorem allB_sound : ∀ v : Value I.Num, allB I v = true → AllNum (DomR3 I) v
  | .null,   _ => trivial
  | .bool _, _ => trivial
  | .num n,  h => domR3B_sound I n h
  | .str _,  _ => trivial
  | .arr vs, h => allBL_sound vs h
  | .obj ms, h => allBO_sound ms h
theorem allBL_sound : ∀ vs : List (Value I.Num), allBL I vs = true → AllNumL (DomR3 I) vs
  | [],      _ => trivial
  | v :: vs, h => ⟨allB_sound v (and_l h), allBL_sound vs (and_r h)⟩
theorem allBO_sound : ∀ ms : List (Key × Value I.Num), allBO I ms = true → AllNumO (DomR3 I) ms
  | [],           _ => trivial
  | (_, v) :: ms, h => ⟨allB_sound v (and_l h), allBO_sound ms (and_r h)⟩
end
mutual
/-- Row 86. -/
theorem allB_complete : ∀ v : Value I.Num, AllNum (DomR3 I) v → allB I v = true
  | .null,   _ => rfl
  | .bool _, _ => rfl
  | .num n,  d => domR3B_complete I n d
  | .str _,  _ => rfl
  | .arr vs, d => allBL_complete vs d
  | .obj ms, d => allBO_complete ms d
theorem allBL_complete : ∀ vs : List (Value I.Num), AllNumL (DomR3 I) vs → allBL I vs = true
  | [],      _ => rfl
  | v :: vs, d => and_i (allB_complete v d.1) (allBL_complete vs d.2)
theorem allBO_complete : ∀ ms : List (Key × Value I.Num), AllNumO (DomR3 I) ms → allBO I ms = true
  | [],           _ => rfl
  | (_, v) :: ms, d => and_i (allB_complete v d.1) (allBO_complete ms d.2)
end

/-- The I-JSON profile as a format. -/
def ProfileFormat : Format where
  Bytes := Value I.Tok
  V     := Value I.Num
  p     := parseV I
  print := printV I
  norm  := canon
  Dom   := AllNum (DomR3 I)

/-- Row 82. -/
theorem profile_roundtrip : RoundTrip (ProfileFormat I) := fun v d =>
  value_rt I (canon v) (allnum_canon (DomR3 I) v d)

/-- Row 83. -/
theorem profile_closure (v : Value I.Num) (d : AllNum (DomR3 I) v) :
    Canonical (ProfileFormat I) (c (ProfileFormat I) v) :=
  closure (F := ProfileFormat I) canon_idem (profile_roundtrip I) (allnum_canon (DomR3 I)) v d

/-- Row 87. -/
theorem profile_gate_closure (tokEq : I.Tok → I.Tok → Bool)
    (snd : ∀ a b, tokEq a b = true → a = b) (rfl_ : ∀ a, tokEq a a = true) :
    CanonicalGate (ProfileFormat I) (checkRef (F := ProfileFormat I) (allB I) (eqV tokEq)) :=
  gate_closure (F := ProfileFormat I) (allB I) (eqV tokEq) (allB_sound I) (allB_complete I)
    (eqV_sound tokEq snd) (eqV_refl tokEq rfl_)
    canon_idem (profile_roundtrip I) (allnum_canon (DomR3 I))

/-- Row 84. -/
theorem old_closure_fails (n : I.Num) (h : Hole I n) :
    ¬ (∃ w, parseV I (c (ProfileFormat I) (.num n)) = some w) := fun ⟨_, e⟩ =>
  nomatch (parse_hole I n h).symm.trans e
end Lift

/-! ## A second witness: a partial parser and a proper domain -/

def tokEq : Numeral → Numeral → Bool
  | .intTok a, .intTok b => eqN a b
  | .expTok a, .expTok b => eqN a b
  | .intTok _, .expTok _ => false
  | .expTok _, .intTok _ => false
theorem tokEq_sound : ∀ a b, tokEq a b = true → a = b
  | .intTok a, .intTok b, h => congrArg _ (eqN_sound a b h)
  | .expTok a, .expTok b, h => congrArg _ (eqN_sound a b h)
  | .intTok _, .expTok _, h => Bool.noConfusion h
  | .expTok _, .intTok _, h => Bool.noConfusion h
theorem tokEq_refl : ∀ a, tokEq a a = true
  | .intTok a => eqN_refl a
  | .expTok a => eqN_refl a

def toyCheck : Value Numeral → Bool :=
  checkRef (F := ProfileFormat toy) (allB toy) (eqV tokEq)

/-- Row 88. -/
theorem toy_gate : CanonicalGate (ProfileFormat toy) toyCheck :=
  profile_gate_closure toy tokEq tokEq_sound tokEq_refl

/-- Row 89. -/
theorem toy_tv_in_dom :
    TV (ProfileFormat toy) toyCheck (Value.num (Numeral.expTok 2)) (Value.num (Numeral.intTok 2)) :=
  tv_complete (F := ProfileFormat toy) toyCheck canon_idem (profile_roundtrip toy) toy_gate.2
    (Value.num (Numeral.expTok 2)) (Value.num (2 : Nat)) rfl
    (domR3B_sound toy (2 : Nat) rfl)

/-- Row 90. -/
theorem toy_tv_refused (o : Value Numeral) :
    ¬ TV (ProfileFormat toy) toyCheck (Value.num (Numeral.intTok 4)) o := fun ⟨⟨_, e, _⟩, _⟩ =>
  nomatch (e : (none : Option (Value Nat)) = some _)

/-- Row 91. -/
theorem toy_tv_outside_dom (o : Value Numeral) :
    ¬ TV (ProfileFormat toy) toyCheck (Value.num (Numeral.expTok 4)) o := fun ⟨⟨v, e, d⟩, _⟩ => by
  have h : (Value.num (4 : Nat) : Value Nat) = v := some_inj e
  subst h
  exact Bool.noConfusion ((d : DomR3 toy (4 : Nat)).2 rfl)

/-- Row 92. -/
theorem toy_check_noncanonical : toyCheck (Value.num (Numeral.expTok 2)) = false := rfl
/-- Row 93. -/
theorem toy_check_canonical : toyCheck (Value.num (Numeral.intTok 2)) = true := rfl

end KyqProfile
