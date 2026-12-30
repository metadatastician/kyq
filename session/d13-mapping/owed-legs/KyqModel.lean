-- SPDX-License-Identifier: MPL-2.0
/-
Lean leg (route: re-proved) of KyqModel.agda, rows 50 to 70 of the spine
census: 21 of 21.  No axiom.  Imports KyqCodec.lean and CodecCanon.lean.
-/
import KyqCodec
import CodecCanon

namespace KyqModel
open CodecCanon Laws
variable {Num : Type}

/-! ## Decidable normal forms -/

theorem and_l : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
theorem and_r : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, _, h => h
theorem and_i {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

def sortedB : List (Member Num) → Bool
  | []           => true
  | [_]          => true
  | m :: n :: ns => leq m.1 n.1 && sortedB (n :: ns)

mutual
def isNF : Value Num → Bool
  | .null   => true
  | .bool _ => true
  | .num _  => true
  | .str _  => true
  | .arr vs => isNFL vs
  | .obj ms => isNFO ms && sortedB ms
def isNFL : List (Value Num) → Bool
  | []      => true
  | v :: vs => isNF v && isNFL vs
def isNFO : List (Member Num) → Bool
  | []           => true
  | (_, v) :: ms => isNF v && isNFO ms
end

theorem sortedB_sound : ∀ ms : List (Member Num), sortedB ms = true → Sorted ms
  | [],           _ => trivial
  | [_],          _ => trivial
  | _ :: n :: ns, h => ⟨and_l h, sortedB_sound (n :: ns) (and_r h)⟩
theorem sortedB_complete : ∀ ms : List (Member Num), Sorted ms → sortedB ms = true
  | [],           _ => rfl
  | [_],          _ => rfl
  | _ :: n :: ns, h => and_i h.1 (sortedB_complete (n :: ns) h.2)

mutual
theorem isNF_sound : ∀ v : Value Num, isNF v = true → NF v
  | .null,   _ => trivial
  | .bool _, _ => trivial
  | .num _,  _ => trivial
  | .str _,  _ => trivial
  | .arr vs, h => isNFL_sound vs h
  | .obj ms, h => ⟨isNFO_sound ms (and_l h), sortedB_sound ms (and_r h)⟩
theorem isNFL_sound : ∀ vs : List (Value Num), isNFL vs = true → NFL vs
  | [],      _ => trivial
  | v :: vs, h => ⟨isNF_sound v (and_l h), isNFL_sound vs (and_r h)⟩
theorem isNFO_sound : ∀ ms : List (Member Num), isNFO ms = true → NFO ms
  | [],           _ => trivial
  | (_, v) :: ms, h => ⟨isNF_sound v (and_l h), isNFO_sound ms (and_r h)⟩
end
mutual
theorem isNF_complete : ∀ v : Value Num, NF v → isNF v = true
  | .null,   _ => rfl
  | .bool _, _ => rfl
  | .num _,  _ => rfl
  | .str _,  _ => rfl
  | .arr vs, h => isNFL_complete vs h
  | .obj ms, h => and_i (isNFO_complete ms h.1) (sortedB_complete ms h.2)
theorem isNFL_complete : ∀ vs : List (Value Num), NFL vs → isNFL vs = true
  | [],      _ => rfl
  | v :: vs, h => and_i (isNF_complete v h.1) (isNFL_complete vs h.2)
theorem isNFO_complete : ∀ ms : List (Member Num), NFO ms → isNFO ms = true
  | [],           _ => rfl
  | (_, v) :: ms, h => and_i (isNF_complete v h.1) (isNFO_complete ms h.2)
end

/-! ## The model format -/

variable (Num)

def model : Format where
  Bytes := Value Num
  V     := Value Num
  p     := some
  print := fun v => v
  norm  := canon
  Dom   := fun _ => True

def checkNF : Value Num → Bool := isNF

/-- Row 50. -/
theorem model_normidem : NormIdem (model Num) := canon_idem
/-- Row 51. -/
theorem model_roundtrip : RoundTrip (model Num) := fun _ _ => rfl
/-- Row 52. -/
theorem model_nonmalleable : NonMalleable (model Num) (checkNF Num) := fun b h =>
  ⟨b, rfl, trivial, (nf_fixed b (isNF_sound b h)).symm⟩
/-- Row 53. -/
theorem model_complete : Complete (model Num) (checkNF Num) := fun v _ =>
  isNF_complete (canon v) (canon_nf v)
/-- Row 54. -/
theorem model_tv (i o : Value Num) : TV (model Num) (checkNF Num) i o ↔
    ∃ vi, some i = some vi ∧ True ∧ o = c (model Num) vi :=
  tv_iff (F := model Num) (checkNF Num) (model_normidem Num) (model_roundtrip Num)
    ⟨model_nonmalleable Num, model_complete Num⟩ i o

/-! ## Countermodels -/

def unsorted : Value Num := .obj [([1], .null), ([0], .null)]
theorem unsorted_moved : ¬ (unsorted Num = canon (unsorted Num)) := fun h => nomatch h

def checkLoose : Value Num → Bool := fun _ => true

/-- Row 55. -/
theorem loose_validity : ValidityGate (model Num) (checkLoose Num) := fun b =>
  ⟨fun _ => ⟨b, rfl, trivial⟩, fun _ => rfl⟩
/-- Row 56. -/
theorem loose_not_nonmalleable : ¬ NonMalleable (model Num) (checkLoose Num) := fun nm =>
  match nm (unsorted Num) rfl with
  | ⟨_, e, _, u⟩ => unsorted_moved Num (u.trans (congrArg canon (some_inj e).symm))

def idX : Crossing (model Num) (model Num) := ⟨fun v => v, fun v => v⟩

/-- Row 57. -/
theorem covered_not_enough : CrossingLaws.RoundTripE (idX Num) ∧
    CrossingLaws.CoveredE (idX Num) (fun _ => True) ∧
    ¬ NonMalleable (model Num) (checkLoose Num) :=
  ⟨fun _ _ => rfl, fun t _ => ⟨t, trivial, rfl⟩, loose_not_nonmalleable Num⟩

/-- Row 59. -/
theorem one_arg_not_tv :
    ¬ (∀ i o : Value Num, checkNF Num o = true → o = c (model Num) i) := fun h =>
  nomatch h (.obj [([0], .null)]) .null rfl

/-- Row 60. -/
theorem model_separates : NormSeparates (model Num) Sim := ker_sound

-- No catch-all patterns here: Lean compiles them with propext.
def isNull : Value Num → Bool
  | .null   => true
  | .bool _ => false
  | .num _  => false
  | .str _  => false
  | .arr _  => false
  | .obj _  => false
theorem isNull_sound : ∀ b : Value Num, isNull Num b = true → b = .null
  | .null,   _ => rfl
  | .bool _, h => Bool.noConfusion h
  | .num _,  h => Bool.noConfusion h
  | .str _,  h => Bool.noConfusion h
  | .arr _,  h => Bool.noConfusion h
  | .obj _,  h => Bool.noConfusion h

def coarse : Format where
  Bytes := Value Num
  V     := Value Num
  p     := some
  print := fun v => v
  norm  := fun _ => .null
  Dom   := fun _ => True

/-- Row 61. -/
theorem coarse_gate : CanonicalGate (coarse Num) (isNull Num) :=
  ⟨fun b h => ⟨b, rfl, trivial, isNull_sound Num b h⟩, fun _ _ => rfl⟩
/-- Row 62. -/
theorem coarse_rt : RoundTrip (coarse Num) := fun _ _ => rfl
/-- Row 63. -/
theorem coarse_idem : NormIdem (coarse Num) := fun _ => rfl

def dropX : Crossing (coarse Num) (model Num) := ⟨fun _ => .null, fun _ => .null⟩

/-- Row 64. -/
theorem coarse_norm_faithful :
    CrossingLaws.FaithfulE (dropX Num) (fun t => t = .null) (checkNF Num) :=
  ⟨fun _ _ => rfl, fun _ e => ⟨.null, trivial, congrArg canon e.symm⟩, model_nonmalleable Num⟩
/-- Row 65. -/
theorem coarse_not_separating : ¬ NormSeparates (coarse Num) Sim := fun ns =>
  nomatch ns (.bool true) (.bool false) rfl

def dropM : Crossing (model Num) (model Num) := ⟨fun _ => .null, fun _ => .null⟩

/-- Row 66. -/
theorem drop_not_faithful : ¬ CrossingLaws.RoundTripE (dropM Num) := fun rt =>
  nomatch (rt (.bool true) trivial : (Value.null : Value Num) = .bool true)

def unwrap : Value Num → Value Num
  | .null   => .null
  | .bool _ => .null
  | .num _  => .null
  | .str _  => .null
  | .arr vs => match vs with
    | []           => .null
    | [v]          => v
    | _ :: _ :: _  => .null
  | .obj _  => .null
def wrapX : Crossing (model Num) (model Num) := ⟨fun v => .arr [v], unwrap Num⟩

/-- Row 67. -/
theorem wrap_roundtrip : CrossingLaws.RoundTripE (wrapX Num) := fun _ _ => rfl
/-- Row 68. -/
theorem wrap_covered_image :
    CrossingLaws.CoveredE (wrapX Num) (fun t => ∃ s : Value Num, t = .arr [s]) :=
  fun _ ⟨s, e⟩ => ⟨s, trivial, congrArg canon e.symm⟩
/-- Row 69. -/
theorem wrap_not_covered : ¬ CrossingLaws.CoveredE (wrapX Num) (fun _ => True) := fun cov =>
  match cov (.null : Value Num) trivial with
  | ⟨s, _, e⟩ => nomatch (e : (Value.arr [canon s] : Value Num) = .null)
/-- Row 70. -/
theorem covered_vacuous : CrossingLaws.CoveredE (wrapX Num) (fun _ => False) :=
  fun _ h => h.elim

/-- Row 58. -/
theorem validity_not_tv_sound :
    ¬ (∀ check : Value Num → Bool, ValidityGate (model Num) check →
        ∀ i o vi : Value Num, some i = some vi → True → check o = true →
        (∃ vo, some o = some vo ∧ Eqv (model Num) vo vi) → o = c (model Num) vi) := fun h =>
  unsorted_moved Num (h (checkLoose Num) (loose_validity Num) (unsorted Num) (unsorted Num)
    (unsorted Num) rfl trivial rfl ⟨unsorted Num, rfl, rfl⟩)

end KyqModel
