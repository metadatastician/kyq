(* SPDX-License-Identifier: MPL-2.0 *)
(* Rocq leg (route: re-proved) of the 9 canonical-form theorems of ruling D13
   that CodecSpine.v leaves owed: THY-4 (rows 7 to 10) and THY-7 (rows 15 and
   17 to 20).  With CodecSpine.v it covers 20 of 20 of THY-2 to THY-7.

   Agda source of truth: CodecValue and CodecRecursive (in metadatastician/kyq:
   KyqValue and KyqRecursive).  Definitions are those of CodecSpine.v, so the
   correspondence choices recorded for that file hold here too.  Row 9 is
   already proved in CodecSpine.v for any payload; here it is restated at the
   payload the Agda theorem has. *)

From Coq Require Import List Permutation.
Import ListNotations.
From KyqProofs Require Import KyqSpine.

Section Owed.

Variable Num : Type.

Notation value := (value Num).
Notation canon := (canon Num).
Notation NF := (NF Num).
Notation WF := (WF Num).
Notation sim := (sim Num).

(* y is the canonical form of some value (Agda: Fibre). *)
Definition fibre (y : value) : Prop := exists x : value, canon x = y.

(* Row 7, THY-4 (Agda: nf-covered). *)
Theorem nf_covered : forall v, NF v -> fibre v.
Proof. intros v H. exists v. now apply nf_fixed. Qed.

(* Row 8, THY-4 (Agda: image-nf). *)
Theorem image_nf : forall y, fibre y -> NF y.
Proof. intros y [x <-]. apply canon_nf. Qed.

(* Row 9, THY-4 (Agda: isort-perm). *)
Theorem isort_perm_members : forall ms : list (key * value),
  Permutation ms (isort value ms).
Proof. intros ms. apply isort_perm. Qed.

(* Row 10, THY-4 (Agda: canon-not-id). *)
Theorem canon_not_id : ~ (forall v, canon v = v).
Proof.
  intros H.
  specialize (H (VObj Num [([1], VNull Num); ([0], VNull Num)])).
  simpl in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* canon keeps well-formedness.                                        *)

(* Row 17, THY-7 (Agda: canon-wf). *)
Theorem canon_wf : forall v, WF v -> WF (canon v).
Proof.
  apply (value_ind' Num (fun v => WF v -> WF (canon v)));
    try (intros; simpl; constructor; fail).
  - intros vs IH H. inversion H as [| | | |? Hv|]; subst. simpl. constructor.
    rewrite Forall_map. rewrite Forall_forall in *. auto.
  - intros ms IH H. inversion H as [| | | | |? D F]; subst.
    rewrite canon_obj. constructor.
    + eapply Permutation_NoDup; [apply Permutation_map, isort_perm|].
      now rewrite fst_canonM.
    + eapply Forall_perm; [apply isort_perm|].
      rewrite Forall_map. rewrite Forall_forall in *.
      intros [k w] Hin. exact (IH _ Hin (F _ Hin)).
Qed.

(* ------------------------------------------------------------------ *)
(* sim as membership, and its symmetry and transitivity.               *)

Lemma sim_obj_intro : forall ms ns : list (key * value),
  (forall m, In m ms -> exists n, In n ns /\ fst m = fst n /\ sim (snd m) (snd n)) ->
  (forall n, In n ns -> exists m, In m ms /\ fst n = fst m /\ sim (snd n) (snd m)) ->
  sim (VObj Num ms) (VObj Num ns).
Proof.
  intros ms ns A B. constructor; apply Forall_forall; intros x Hx;
    apply Exists_exists; auto.
Qed.

Lemma sim_obj_elim : forall ms ns : list (key * value),
  sim (VObj Num ms) (VObj Num ns) ->
  (forall m, In m ms -> exists n, In n ns /\ fst m = fst n /\ sim (snd m) (snd n)) /\
  (forall n, In n ns -> exists m, In m ms /\ fst n = fst m /\ sim (snd n) (snd m)).
Proof.
  intros ms ns H. destruct (sim_obj_inv _ _ _ H) as [A B].
  rewrite Forall_forall in A, B.
  split; intros x Hx; apply Exists_exists; auto.
Qed.

Lemma sim_sym : forall v w, sim v w -> sim w v.
Proof.
  apply (value_ind' Num (fun v => forall w, sim v w -> sim w v));
    try (intros; match goal with H : sim _ _ |- _ => inversion H; subst; constructor end; fail).
  - intros vs IH w H. inversion H as [| | | |? ws F|]; subst. constructor.
    clear H. induction F as [|x y vs ws Hxy F IHF]; constructor;
      inversion IH; subst; auto.
  - intros ms _ w H. inversion H; subst. now constructor.
Qed.

(* Transitivity composes on both sides at once: the reverse half of an
   object needs the induction hypothesis on the other side. *)
Lemma sim_comp : forall v,
  (forall u w, sim u v -> sim v w -> sim u w).
Proof.
  apply (value_ind' Num (fun v => forall u w, sim u v -> sim v w -> sim u w));
    try (intros; repeat match goal with H : sim _ _ |- _ => inversion H; subst; clear H end;
         constructor; fail).
  - intros vs IH u w Hu Hw.
    inversion Hu as [| | | |us ? Fu|]; subst. inversion Hw as [| | | |? ws Fw|]; subst.
    constructor. clear Hu Hw. revert us ws Fu Fw.
    induction IH as [|x vs Hx _ IHv]; intros us ws Fu Fw;
      inversion Fu; inversion Fw; subst; constructor; eauto.
  - intros ns IH u w Hu Hw.
    destruct u as [| | | | |ms]; try (inversion Hu; fail).
    destruct w as [| | | | |ps]; try (inversion Hw; fail).
    destruct (sim_obj_elim _ _ Hu) as [A1 B1]. destruct (sim_obj_elim _ _ Hw) as [A2 B2].
    rewrite Forall_forall in IH.
    apply sim_obj_intro.
    + intros m Hm. destruct (A1 m Hm) as [n [Hn [E1 S1]]].
      destruct (A2 n Hn) as [p [Hp [E2 S2]]].
      exists p. split; [exact Hp|]. split; [now rewrite E1|]. now apply (IH n Hn).
    + intros p Hp. destruct (B2 p Hp) as [n [Hn [E2 S2]]].
      destruct (B1 n Hn) as [m [Hm [E1 S1]]].
      exists m. split; [exact Hm|]. split; [now rewrite E2|]. now apply (IH n Hn).
Qed.

Lemma sim_trans : forall u v w, sim u v -> sim v w -> sim u w.
Proof. intros u v w. apply sim_comp. Qed.

(* ------------------------------------------------------------------ *)
(* The kernel of canon.                                                *)

(* Row 18, THY-7 (Agda: ~-canon). *)
Theorem sim_canon : forall v, sim v (canon v).
Proof.
  apply (value_ind' Num (fun v => sim v (canon v))); try (intros; constructor; fail).
  - intros vs IH. simpl. constructor. induction IH; simpl; constructor; auto.
  - intros ms IH. rewrite canon_obj. rewrite Forall_forall in IH.
    apply sim_obj_intro.
    + intros [k v] Hin. exists (k, canon v). split; [|split; [reflexivity | exact (IH _ Hin)]].
      eapply Permutation_in; [apply isort_perm|].
      apply (in_map (canonM Num)) in Hin. exact Hin.
    + intros n Hin.
      apply (Permutation_in _ (Permutation_sym (isort_perm _ _))) in Hin.
      apply in_map_iff in Hin. destruct Hin as [[k v] [<- Hin]].
      exists (k, v). split; [exact Hin|]. split; [reflexivity|].
      apply sim_sym. exact (IH _ Hin).
Qed.

(* Row 19, THY-7 (Agda: ker-sound). *)
Theorem ker_sound : forall v w, canon v = canon w -> sim v w.
Proof.
  intros v w E. apply sim_trans with (canon v); [apply sim_canon|].
  rewrite E. apply sim_sym, sim_canon.
Qed.

(* Row 20, THY-7 (Agda: ker-canon). *)
Theorem ker_canon : forall v w, WF v -> WF w -> (canon v = canon w <-> sim v w).
Proof.
  intros v w Wv Ww. split; [apply ker_sound | now apply canon_resp].
Qed.

(* Row 15, THY-7 (Agda: canon-resp-needs-wf). *)
Theorem canon_resp_needs_wf : ~ (forall v w, sim v w -> canon v = canon w).
Proof.
  intros H.
  assert (E : sim (VObj Num [([0], VBool Num true); ([0], VBool Num false)])
                  (VObj Num [([0], VBool Num false); ([0], VBool Num true)])).
  { apply sim_obj_intro; intros m [<-|[<-|[]]]; simpl.
    - exists ([0], VBool Num true). simpl. repeat split; auto; constructor.
    - exists ([0], VBool Num false). simpl. repeat split; auto; constructor.
    - exists ([0], VBool Num false). simpl. repeat split; auto; constructor.
    - exists ([0], VBool Num true). simpl. repeat split; auto; constructor. }
  apply H in E. simpl in E. discriminate E.
Qed.

End Owed.
