(* SPDX-License-Identifier: MPL-2.0 *)
(* Rocq leg (route: re-proved) of the 34 generic theorems of KyqCodec.agda and
   KyqModel.agda that KyqSpine.v leaves owed: rows 36 to 58 and 60 to 70 of
   the spine census.  With KyqSpine.v (rows 33, 34, 35 and 59) the 38 theorems
   that stay in kyq under ruling D13 are all covered.

   A format is a record here, as in Agda.  c, equiv, NonMalleable, RoundTrip,
   Complete, NormIdem and TV are those of KyqSpine.v (Section TV), applied to
   the record's fields, so one set of definitions serves both files. *)

From Coq Require Import List Bool.
Import ListNotations.
From KyqProofs Require Import KyqSpine KyqKernel.

Record format : Type := {
  Bytes : Type;
  V : Type;
  parse : Bytes -> option V;
  print : V -> Bytes;
  norm : V -> V;
  Dom : V -> Prop }.

Section Laws.
Variable F : format.

Definition Eqv (v w : V F) : Prop := equiv (V F) (norm F) v w.
Definition cf (v : V F) : Bytes F := c (Bytes F) (V F) (print F) (norm F) v.
Definition InDom (b : Bytes F) : Prop := exists v, parse F b = Some v /\ Dom F v.
Definition NIdem : Prop := NormIdem (V F) (norm F).
Definition RT : Prop := RoundTrip (Bytes F) (V F) (parse F) (print F) (norm F) (Dom F).
Definition NM (check : Bytes F -> bool) : Prop :=
  NonMalleable (Bytes F) (V F) (parse F) (print F) (norm F) (Dom F) check.
Definition Compl (check : Bytes F -> bool) : Prop :=
  Complete (Bytes F) (V F) (print F) (norm F) (Dom F) check.
Definition TVal (check : Bytes F -> bool) (i o : Bytes F) : Prop :=
  TV (Bytes F) (V F) (parse F) (norm F) (Dom F) check i o.
Definition CanonicalGate (check : Bytes F -> bool) : Prop := NM check /\ Compl check.
Definition ValidityGate (check : Bytes F -> bool) : Prop :=
  forall b, check b = true <-> InDom b.
Definition Canonical (b : Bytes F) : Prop :=
  exists v, parse F b = Some v /\ Dom F v /\ b = cf v.
Definition DomClosed : Prop := forall v, Dom F v -> Dom F (norm F v).
Definition NormSeparates (sem : V F -> V F -> Prop) : Prop :=
  forall v w, norm F v = norm F w -> sem v w.

(* Row 38 (Agda roundtrip with the kernel relation). *)
Theorem roundtrip_eqv : NIdem -> RT -> forall v, Dom F v ->
  exists w, parse F (cf v) = Some w /\ Eqv w v.
Proof. intros Id R v D. exists (norm F v). split; [now apply R | apply Id]. Qed.

(* Row 37. *)
Theorem c_resp : forall v w, Eqv v w -> cf v = cf w.
Proof. intros v w E. unfold cf, c. now rewrite E. Qed.

(* Row 36. *)
Theorem closure : NIdem -> RT -> DomClosed -> forall v, Dom F v -> Canonical (cf v).
Proof.
  intros Id R Dc v D. exists (norm F v).
  split; [now apply R|]. split; [now apply Dc|].
  unfold cf, c. now rewrite Id.
Qed.

Section RefCheck.
Variable domB : V F -> bool.
Hypothesis domB_sound : forall v, domB v = true -> Dom F v.
Hypothesis domB_complete : forall v, Dom F v -> domB v = true.
Variable eqB : Bytes F -> Bytes F -> bool.
Hypothesis eqB_sound : forall a b, eqB a b = true -> a = b.
Hypothesis eqB_refl : forall a, eqB a a = true.

Definition checkRef (b : Bytes F) : bool :=
  match parse F b with
  | None => false
  | Some v => domB v && eqB b (cf v)
  end.

(* Row 40. *)
Theorem ref_nonmalleable : NM checkRef.
Proof.
  intros b H. unfold checkRef in H. destruct (parse F b) as [v|]; [|discriminate].
  apply andb_true_iff in H. destruct H as [H1 H2].
  exists v. split; [reflexivity|]. split; [now apply domB_sound | now apply eqB_sound].
Qed.

(* Row 41. *)
Theorem ref_complete : NIdem -> RT -> DomClosed -> Compl checkRef.
Proof.
  intros Id R Dc v D. fold (cf v). unfold checkRef.
  replace (parse F (cf v)) with (Some (norm F v)) by (symmetry; now apply R).
  rewrite domB_complete by now apply Dc. simpl.
  rewrite (c_resp (norm F v) v (Id v)). apply eqB_refl.
Qed.

(* Row 42. *)
Theorem gate_closure : NIdem -> RT -> DomClosed -> CanonicalGate checkRef.
Proof. intros. split; [apply ref_nonmalleable | now apply ref_complete]. Qed.
End RefCheck.

(* Row 39. *)
Theorem canonical_gate_valid : forall check, NM check ->
  forall b, check b = true -> InDom b.
Proof. intros check Nm b H. destruct (Nm b H) as [v [E [D _]]]. now exists v. Qed.
End Laws.

(* ------------------------------------------------------------------ *)
(* Crossings between two formats, at value level.                      *)

Record crossing (S T : format) : Type := {
  fwd : V S -> V T;
  back : V T -> V S }.
Arguments fwd {S T}.
Arguments back {S T}.

Section Crossing.
Variables S T : format.
Variable X : crossing S T.

Definition RoundTripE : Prop := forall s, Dom S s -> Eqv S (back X (fwd X s)) s.
Definition CoveredE (img : V T -> Prop) : Prop :=
  forall t, img t -> exists s, Dom S s /\ Eqv T (fwd X s) t.
Definition FaithfulE (img : V T -> Prop) (check : Bytes T -> bool) : Prop :=
  RoundTripE /\ CoveredE img /\ NM T check.
Definition RoundTripWrt (R : V S -> V S -> Prop) : Prop :=
  forall s, Dom S s -> R (back X (fwd X s)) s.

(* Row 46. *)
Theorem sem_roundtrip : forall sem, NormSeparates S sem -> RoundTripE ->
  forall s, Dom S s -> sem (back X (fwd X s)) s.
Proof. intros sem Ns R s D. apply Ns. now apply R. Qed.

(* Row 43. *)
Theorem free_eqv_trivial : RoundTripWrt (fun _ _ => True).
Proof. intros s D. exact I. Qed.
End Crossing.

Record declared_loss (S : format) : Type := {
  loss : V S -> V S -> Prop;
  coarser : forall s s', Eqv S s s' -> loss s s' }.

Section Loss.
Variables S T : format.
Variable X : crossing S T.
Variable L : declared_loss S.

Definition RoundTripL : Prop := RoundTripWrt S T X (loss S L).
Definition Collapses : Prop := forall s s', loss S L s s' -> Eqv S s s'.

(* Row 44. *)
Theorem roundtrip_upto : RoundTripE S T X -> RoundTripL.
Proof. intros R s D. apply coarser. now apply R. Qed.

(* Row 45. *)
Theorem upto_lossless : Collapses -> RoundTripL -> RoundTripE S T X.
Proof. intros C R s D. apply C. now apply R. Qed.
End Loss.

Section Chain.
Variables S M U : format.
Variable X : crossing S M.
Variable Y : crossing M U.

Definition compose : crossing S U :=
  {| fwd := fun s => fwd Y (fwd X s); back := fun u => back X (back Y u) |}.

Definition Chain : Prop := forall s, Dom S s -> Dom M (fwd X s).
Definition BackCong : Prop := forall m m', Eqv M m m' -> Eqv S (back X m) (back X m').
Definition FwdCong : Prop := forall m m', Eqv M m m' -> Eqv U (fwd Y m) (fwd Y m').
Definition ImgChain (imgM : V M -> Prop) (imgU : V U -> Prop) : Prop :=
  forall u, imgU u -> exists m, imgM m /\ Eqv U (fwd Y m) u.

(* Row 47. *)
Theorem roundtrip_compose : Chain -> BackCong ->
  RoundTripE S M X -> RoundTripE M U Y -> RoundTripE S U compose.
Proof.
  intros Ch Bc Rx Ry s D. unfold Eqv, equiv in *. simpl.
  rewrite (Bc _ _ (Ry (fwd X s) (Ch s D))). now apply Rx.
Qed.

(* Row 48. *)
Theorem covered_compose : forall imgM imgU, FwdCong -> ImgChain imgM imgU ->
  CoveredE S M X imgM -> CoveredE S U compose imgU.
Proof.
  intros imgM imgU Fc Ic Cx u Iu. destruct (Ic u Iu) as [m [Im E]].
  destruct (Cx m Im) as [s [D E']]. exists s. split; [exact D|].
  unfold Eqv, equiv in *. simpl. rewrite <- E. now apply Fc.
Qed.

(* Row 49. *)
Theorem faithful_compose : forall imgM imgU checkM checkU,
  Chain -> BackCong -> FwdCong -> ImgChain imgM imgU ->
  FaithfulE S M X imgM checkM -> FaithfulE M U Y imgU checkU ->
  FaithfulE S U compose imgU checkU.
Proof.
  intros imgM imgU checkM checkU Ch Bc Fc Ic [Rx [Cx _]] [Ry [_ NmU]].
  split; [now apply roundtrip_compose|].
  split; [now apply (covered_compose imgM) | exact NmU].
Qed.
End Chain.

(* ------------------------------------------------------------------ *)
(* The model format, its gate, and the countermodels.                  *)

Section Model.
Variable Num : Type.
Notation value := (value Num).
Notation canon := (canon Num).
Notation NF := (NF Num).
Notation sim := (sim Num).

Fixpoint sortedB (l : list (key * value)) : bool :=
  match l with
  | [] => true
  | m :: l' =>
      match l' with
      | [] => true
      | n :: _ => leq (fst m) (fst n) && sortedB l'
      end
  end.

Lemma sortedB_spec : forall l, sortedB l = true <-> sorted value l.
Proof.
  induction l as [|m [|n l] IH]; [simpl; tauto | simpl; tauto |].
  change (leq (fst m) (fst n) && sortedB (n :: l) = true <->
          leq (fst m) (fst n) = true /\ sorted value (n :: l)).
  rewrite andb_true_iff, IH. tauto.
Qed.

Fixpoint isNF (v : value) : bool :=
  match v with
  | VArr _ vs => forallb isNF vs
  | VObj _ ms => forallb (fun m => match m with (_, w) => isNF w end) ms && sortedB ms
  | _ => true
  end.

Lemma isNF_spec : forall v, isNF v = true <-> NF v.
Proof.
  apply (value_ind' Num (fun v => isNF v = true <-> NF v));
    try (intros; simpl; split; [constructor | reflexivity]; fail).
  - intros vs IH. simpl. rewrite forallb_forall. rewrite Forall_forall in IH. split.
    + intros H. constructor. apply Forall_forall. intros x Hx. now apply IH, H.
    + intros H x Hx. inversion H as [| | | |? F|]; subst.
      rewrite Forall_forall in F. now apply IH, F.
  - intros ms IH. simpl. rewrite andb_true_iff, forallb_forall, sortedB_spec.
    rewrite Forall_forall in IH. split.
    + intros [H O]. constructor; [|exact O]. apply Forall_forall.
      intros [k w] Hx. apply (IH _ Hx). exact (H _ Hx).
    + intros H. inversion H as [| | | | |? F O]; subst. split; [|exact O].
      rewrite Forall_forall in F. intros [k w] Hx. apply (IH _ Hx). exact (F _ Hx).
Qed.

Definition model : format :=
  {| Bytes := value; V := value; parse := @Some value; print := fun v => v;
     norm := canon; Dom := fun _ => True |}.
Definition checkNF : value -> bool := isNF.

(* Row 50. *)
Theorem model_normidem : NIdem model.
Proof. exact (canon_idem Num). Qed.
(* Row 51. *)
Theorem model_roundtrip : RT model.
Proof. intros v D. reflexivity. Qed.
(* Row 52. *)
Theorem model_nonmalleable : NM model checkNF.
Proof.
  intros b H. exists b. split; [reflexivity|]. split; [exact I|].
  symmetry. now apply nf_fixed, isNF_spec.
Qed.
(* Row 53. *)
Theorem model_complete : Compl model checkNF.
Proof. intros v D. apply isNF_spec. apply canon_nf. Qed.
(* Row 54. *)
Theorem model_tv : forall i o : value, TVal model checkNF i o <->
  exists vi : value, Some i = Some vi /\ True /\ o = cf model vi.
Proof.
  intros i o. apply (tv_iff _ _ (parse model) (print model) (norm model) (Dom model) checkNF).
  - exact model_normidem.
  - exact model_roundtrip.
  - exact model_nonmalleable.
  - exact model_complete.
Qed.

Definition unsorted : value := VObj Num [([1], VNull Num); ([0], VNull Num)].
Lemma unsorted_moved : unsorted <> canon unsorted.
Proof. intros H. simpl in H. discriminate H. Qed.
Definition checkLoose : value -> bool := fun _ => true.

(* Row 55. *)
Theorem loose_validity : ValidityGate model checkLoose.
Proof. intros b. split; [intros _; now exists b | reflexivity]. Qed.
(* Row 56. *)
Theorem loose_not_nonmalleable : ~ NM model checkLoose.
Proof.
  intros Nm. destruct (Nm unsorted eq_refl) as [v [E [_ U]]].
  simpl in E. injection E as <-. exact (unsorted_moved U).
Qed.

Definition idX : crossing model model := {| fwd := fun v : V model => v; back := fun v : V model => v |}.
(* Row 57. *)
Theorem covered_not_enough : RoundTripE _ _ idX /\ CoveredE _ _ idX (fun _ => True) /\
  ~ NM model checkLoose.
Proof.
  split; [intros s D; reflexivity|].
  split; [intros t _; now exists t | exact loose_not_nonmalleable].
Qed.

(* Row 60. *)
Theorem model_separates : NormSeparates model sim.
Proof. exact (ker_sound Num). Qed.

Definition isNull (v : value) : bool := match v with VNull _ => true | _ => false end.
Definition coarse : format :=
  {| Bytes := value; V := value; parse := @Some value; print := fun v => v;
     norm := fun _ => VNull Num; Dom := fun _ => True |}.

(* Row 61. *)
Theorem coarse_gate : CanonicalGate coarse isNull.
Proof.
  split; [|intros v D; reflexivity].
  intros b H. exists b. split; [reflexivity|]. split; [exact I|].
  destruct b; try discriminate H. reflexivity.
Qed.
(* Row 62. *)
Theorem coarse_rt : RT coarse.
Proof. intros v D. reflexivity. Qed.
(* Row 63. *)
Theorem coarse_idem : NIdem coarse.
Proof. intros v. reflexivity. Qed.

Definition dropX : crossing coarse model :=
  {| fwd := fun _ : V coarse => VNull Num : V model; back := fun _ : V model => VNull Num : V coarse |}.
(* Row 64. *)
Theorem coarse_norm_faithful : FaithfulE _ _ dropX (fun t => t = VNull Num) checkNF.
Proof.
  split; [intros s D; reflexivity|].
  split; [|exact model_nonmalleable].
  intros t ->. exists (VNull Num). split; [exact I | reflexivity].
Qed.
(* Row 65. *)
Theorem coarse_not_separating : ~ NormSeparates coarse sim.
Proof.
  intros Ns. specialize (Ns (VBool Num true) (VBool Num false) eq_refl). inversion Ns.
Qed.

Definition dropM : crossing model model :=
  {| fwd := fun _ : V model => VNull Num : V model; back := fun _ : V model => VNull Num : V model |}.
(* Row 66. *)
Theorem drop_not_faithful : ~ RoundTripE _ _ dropM.
Proof. intros R. specialize (R (VBool Num true) I). discriminate R. Qed.

Definition unwrap (v : value) : value :=
  match v with VArr _ [w] => w | _ => VNull Num end.
Definition wrapX : crossing model model :=
  {| fwd := fun v : V model => VArr Num [v] : V model; back := unwrap |}.
(* Row 67. *)
Theorem wrap_roundtrip : RoundTripE _ _ wrapX.
Proof. intros s D. reflexivity. Qed.
(* Row 68. *)
Theorem wrap_covered_image :
  CoveredE _ _ wrapX (fun t => exists s : value, t = VArr Num [s]).
Proof. intros t [s ->]. exists s. split; [exact I | reflexivity]. Qed.
(* Row 69. *)
Theorem wrap_not_covered : ~ CoveredE _ _ wrapX (fun _ => True).
Proof. intros C. destruct (C (VNull Num) I) as [s [_ E]]. discriminate E. Qed.
(* Row 70. *)
Theorem covered_vacuous : CoveredE _ _ wrapX (fun _ => False).
Proof. intros t []. Qed.

(* Row 58. *)
Theorem validity_not_tv_sound :
  ~ (forall check : value -> bool, ValidityGate model check ->
     forall i o vi : value, Some i = Some vi -> True -> check o = true ->
     (exists vo : value, Some o = Some vo /\ Eqv model vo vi) -> o = cf model vi).
Proof.
  intros H. apply unsorted_moved.
  apply (H checkLoose loose_validity unsorted unsorted unsorted eq_refl I eq_refl).
  now exists unsorted.
Qed.
End Model.
