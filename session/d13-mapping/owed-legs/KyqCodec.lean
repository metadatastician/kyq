-- SPDX-License-Identifier: MPL-2.0
/-
Lean leg (route: re-proved) of KyqCodec.agda, rows 33 to 49 of the spine
census: 17 of 17.  Core only; no axiom.

Correspondence choices: Set is Type for data and Prop for statements; Σ, ×
and ⇔ on statements are ∃, ∧ and ↔; Maybe is Option.  Names and argument
order follow the Agda module.
-/

structure Format : Type 1 where
  Bytes : Type
  V     : Type
  p     : Bytes → Option V
  print : V → Bytes
  norm  : V → V
  Dom   : V → Prop

namespace Laws
variable (F : Format)

/-- ≈ is the kernel of norm. -/
def Eqv (v w : F.V) : Prop := F.norm v = F.norm w

/-- ≈ on texts: both parse, and the values are related. -/
def EqvB (b b' : F.Bytes) : Prop :=
  ∃ v, ∃ v', F.p b = some v ∧ F.p b' = some v' ∧ Eqv F v v'

def c (v : F.V) : F.Bytes := F.print (F.norm v)

def InDom (b : F.Bytes) : Prop := ∃ v, F.p b = some v ∧ F.Dom v

def NormIdem : Prop := ∀ v, F.norm (F.norm v) = F.norm v

def RoundTrip : Prop := ∀ v, F.Dom v → F.p (c F v) = some (F.norm v)

def NonMalleable (check : F.Bytes → Bool) : Prop :=
  ∀ b, check b = true → ∃ v, F.p b = some v ∧ F.Dom v ∧ b = c F v

def Complete (check : F.Bytes → Bool) : Prop := ∀ v, F.Dom v → check (c F v) = true

def CanonicalGate (check : F.Bytes → Bool) : Prop := NonMalleable F check ∧ Complete F check

def ValidityGate (check : F.Bytes → Bool) : Prop := ∀ b, check b = true ↔ InDom F b

def Canonical (b : F.Bytes) : Prop := ∃ v, F.p b = some v ∧ F.Dom v ∧ b = c F v

def DomClosed : Prop := ∀ v, F.Dom v → F.Dom (F.norm v)

def NormSeparates (sem : F.V → F.V → Prop) : Prop :=
  ∀ v w, F.norm v = F.norm w → sem v w

def TV (check : F.Bytes → Bool) (i o : F.Bytes) : Prop :=
  InDom F i ∧ check o = true ∧ EqvB F o i

variable {F}

theorem some_inj {A : Type} {a b : A} (h : some a = some b) : a = b := by
  cases h; rfl

/-- Row 38 (Agda `roundtrip≈`). -/
theorem roundtrip_eqv (idem : NormIdem F) (rt : RoundTrip F) (v : F.V) (d : F.Dom v) :
    ∃ w, F.p (c F v) = some w ∧ Eqv F w v :=
  ⟨F.norm v, rt v d, idem v⟩

/-- Row 37. -/
theorem c_resp (v w : F.V) (e : Eqv F v w) : c F v = c F w := congrArg F.print e

/-- Row 36. -/
theorem closure (idem : NormIdem F) (rt : RoundTrip F) (dc : DomClosed F)
    (v : F.V) (d : F.Dom v) : Canonical F (c F v) :=
  ⟨F.norm v, rt v d, dc v d, congrArg F.print (idem v).symm⟩

section RefCheck
variable (domB : F.V → Bool) (eqB : F.Bytes → F.Bytes → Bool)

def chk (b : F.Bytes) : Option F.V → Bool
  | none   => false
  | some v => match domB v with
    | true  => eqB b (c F v)
    | false => false

def checkRef (b : F.Bytes) : Bool := chk domB eqB b (F.p b)

theorem chk_sound (dsound : ∀ v, domB v = true → F.Dom v)
    (esound : ∀ a b, eqB a b = true → a = b) (b : F.Bytes) :
    ∀ m, chk domB eqB b m = true → ∃ v, m = some v ∧ F.Dom v ∧ b = c F v
  | none,   h => nomatch h
  | some v, h => by
    cases e : domB v with
    | true =>
      have h' : (match domB v with | true => eqB b (c F v) | false => false) = true := h
      rw [e] at h'
      exact ⟨v, rfl, dsound v e, esound _ _ h'⟩
    | false =>
      have h' : (match domB v with | true => eqB b (c F v) | false => false) = true := h
      rw [e] at h'
      nomatch h'

/-- Row 40. -/
theorem ref_nonmalleable (dsound : ∀ v, domB v = true → F.Dom v)
    (esound : ∀ a b, eqB a b = true → a = b) : NonMalleable F (checkRef domB eqB) :=
  fun b h => chk_sound domB eqB dsound esound b (F.p b) h

/-- Row 41. -/
theorem ref_complete (dcomplete : ∀ v, F.Dom v → domB v = true)
    (erefl : ∀ a, eqB a a = true)
    (idem : NormIdem F) (rt : RoundTrip F) (dc : DomClosed F) :
    Complete F (checkRef domB eqB) := fun v d => by
  show chk domB eqB (c F v) (F.p (c F v)) = true
  rw [rt v d]
  show (match domB (F.norm v) with
    | true => eqB (c F v) (c F (F.norm v)) | false => false) = true
  rw [dcomplete _ (dc v d), c_resp (F.norm v) v (idem v)]
  exact erefl _

/-- Row 42. -/
theorem gate_closure (dsound : ∀ v, domB v = true → F.Dom v)
    (dcomplete : ∀ v, F.Dom v → domB v = true)
    (esound : ∀ a b, eqB a b = true → a = b) (erefl : ∀ a, eqB a a = true)
    (idem : NormIdem F) (rt : RoundTrip F) (dc : DomClosed F) :
    CanonicalGate F (checkRef domB eqB) :=
  ⟨ref_nonmalleable domB eqB dsound esound,
   ref_complete domB eqB dcomplete erefl idem rt dc⟩
end RefCheck

/-- Row 39. -/
theorem canonical_gate_valid (check : F.Bytes → Bool) (nm : NonMalleable F check)
    (b : F.Bytes) (h : check b = true) : InDom F b :=
  match nm b h with
  | ⟨v, e, d, _⟩ => ⟨v, e, d⟩

/-- Row 33. -/
theorem tv_sound (check : F.Bytes → Bool) (nm : NonMalleable F check)
    (i o : F.Bytes) (vi : F.V) (_ : F.p i = some vi) (_ : F.Dom vi)
    (ok : check o = true) (r : ∃ vo, F.p o = some vo ∧ Eqv F vo vi) : o = c F vi :=
  match r, nm o ok with
  | ⟨_, po, e⟩, ⟨vo', po', _, eo⟩ =>
    eo.trans (c_resp vo' vi (some_inj (po.symm.trans po') ▸ e))

/-- Row 34. -/
theorem tv_complete (check : F.Bytes → Bool) (idem : NormIdem F) (rt : RoundTrip F)
    (cp : Complete F check) (i : F.Bytes) (vi : F.V) (e : F.p i = some vi) (d : F.Dom vi) :
    TV F check i (c F vi) :=
  ⟨⟨vi, e, d⟩, cp vi d, F.norm vi, vi, rt vi d, e, idem vi⟩

/-- Row 35. -/
theorem tv_iff (check : F.Bytes → Bool) (idem : NormIdem F) (rt : RoundTrip F)
    (g : CanonicalGate F check) (i o : F.Bytes) :
    TV F check i o ↔ ∃ vi, F.p i = some vi ∧ F.Dom vi ∧ o = c F vi :=
  ⟨fun ⟨⟨vi, pi, d⟩, ok, vo, _, po, pi', r⟩ =>
      ⟨vi, pi, d, tv_sound check g.1 i o vi pi d ok
        ⟨vo, po, some_inj (pi'.symm.trans pi) ▸ r⟩⟩,
   fun ⟨vi, pi, d, e⟩ => e ▸ tv_complete check idem rt g.2 i vi pi d⟩
end Laws

/-! ## Crossings between two formats, at value level -/

structure Crossing (S T : Format) where
  fwd  : S.V → T.V
  back : T.V → S.V

namespace CrossingLaws
variable {S T : Format} (X : Crossing S T)

def RoundTripE : Prop := ∀ s, S.Dom s → Laws.Eqv S (X.back (X.fwd s)) s

def CoveredE (img : T.V → Prop) : Prop :=
  ∀ t, img t → ∃ s, S.Dom s ∧ Laws.Eqv T (X.fwd s) t

def FaithfulE (img : T.V → Prop) (check : T.Bytes → Bool) : Prop :=
  RoundTripE X ∧ CoveredE X img ∧ Laws.NonMalleable T check

def RoundTripWrt (R : S.V → S.V → Prop) : Prop := ∀ s, S.Dom s → R (X.back (X.fwd s)) s

/-- Row 46. -/
theorem sem_roundtrip (sem : S.V → S.V → Prop) (ns : Laws.NormSeparates S sem)
    (rt : RoundTripE X) (s : S.V) (d : S.Dom s) : sem (X.back (X.fwd s)) s :=
  ns _ _ (rt s d)

/-- Row 43 (Agda `free-≈-trivial`). -/
theorem free_eqv_trivial : RoundTripWrt X (fun _ _ => True) := fun _ _ => trivial
end CrossingLaws

structure DeclaredLoss (S : Format) where
  rel     : S.V → S.V → Prop
  coarser : ∀ s s', Laws.Eqv S s s' → rel s s'

namespace LossLaws
variable {S T : Format} (X : Crossing S T) (L : DeclaredLoss S)

def RoundTripL : Prop := CrossingLaws.RoundTripWrt X L.rel

/-- Row 44. -/
theorem roundtrip_upto (rt : CrossingLaws.RoundTripE X) : RoundTripL X L :=
  fun s d => L.coarser _ _ (rt s d)

def Collapses : Prop := ∀ s s', L.rel s s' → Laws.Eqv S s s'

/-- Row 45. -/
theorem upto_lossless (col : Collapses L) (rt : RoundTripL X L) :
    CrossingLaws.RoundTripE X := fun s d => col _ _ (rt s d)
end LossLaws

/-! ## Composition along a chain -/

def compose {S M U : Format} (X : Crossing S M) (Y : Crossing M U) : Crossing S U where
  fwd  := fun s => Y.fwd (X.fwd s)
  back := fun u => X.back (Y.back u)

namespace Compose
variable {S M U : Format} (X : Crossing S M) (Y : Crossing M U)

def Chain : Prop := ∀ s, S.Dom s → M.Dom (X.fwd s)
def BackCong : Prop := ∀ m m', Laws.Eqv M m m' → Laws.Eqv S (X.back m) (X.back m')
def FwdCong : Prop := ∀ m m', Laws.Eqv M m m' → Laws.Eqv U (Y.fwd m) (Y.fwd m')
def ImgChain (imgM : M.V → Prop) (imgU : U.V → Prop) : Prop :=
  ∀ u, imgU u → ∃ m, imgM m ∧ Laws.Eqv U (Y.fwd m) u

/-- Row 47. -/
theorem roundtrip_compose (ch : Chain X) (bc : BackCong X)
    (rx : CrossingLaws.RoundTripE X) (ry : CrossingLaws.RoundTripE Y) :
    CrossingLaws.RoundTripE (compose X Y) :=
  fun s d => (bc _ _ (ry (X.fwd s) (ch s d))).trans (rx s d)

/-- Row 48. -/
theorem covered_compose (imgM : M.V → Prop) (imgU : U.V → Prop) (fc : FwdCong Y)
    (ic : ImgChain Y imgM imgU) (cx : CrossingLaws.CoveredE X imgM) :
    CrossingLaws.CoveredE (compose X Y) imgU := fun u iu =>
  match ic u iu with
  | ⟨m, im, e⟩ => match cx m im with
    | ⟨s, d, e'⟩ => ⟨s, d, (fc _ _ e').trans e⟩

/-- Row 49. -/
theorem faithful_compose (imgM : M.V → Prop) (imgU : U.V → Prop)
    (checkM : M.Bytes → Bool) (checkU : U.Bytes → Bool)
    (ch : Chain X) (bc : BackCong X) (fc : FwdCong Y) (ic : ImgChain Y imgM imgU)
    (fx : CrossingLaws.FaithfulE X imgM checkM)
    (fy : CrossingLaws.FaithfulE Y imgU checkU) :
    CrossingLaws.FaithfulE (compose X Y) imgU checkU :=
  ⟨roundtrip_compose X Y ch bc fx.1 fy.1, covered_compose X Y imgM imgU fc ic fx.2.1, fy.2.2⟩
end Compose
