(* SPDX-License-Identifier: MPL-2.0 *)
(* Rocq leg (route: re-proved) of KyqProfile.agda, rows 71 to 93 of the spine
   census: 23 of 23.  It uses KyqSpine.v for values and canon, and
   KyqCodecOwed.v for formats and the codec laws.

   Correspondence choices: AllNum is an inductive predicate here and a
   recursive function in Agda; the safe range of the toy is Nat.leb; Agda's
   modules Profile and Lift are functions of a num_iface. *)

From Coq Require Import List Bool Arith.
Import ListNotations.
From KyqProofs Require Import KyqSpine KyqKernel KyqCodecOwed.

Record num_iface : Type := {
  Num : Type;
  Tok : Type;
  val : Tok -> option Num;
  intForm : Tok -> bool;
  safe : Num -> bool;
  show : Num -> Tok;
  show_val : forall n, val (show n) = Some n }.

Section Profile.
Variable I : num_iface.

Definition gate {A : Type} (b : bool) (n : A) : option A := if b then None else Some n.
Definition readFrom (t : Tok I) (r : option (Num I)) : option (Num I) :=
  match r with
  | None => None
  | Some n => gate (intForm I t && negb (safe I n)) n
  end.
Definition readP (t : Tok I) : option (Num I) := readFrom t (val I t).

Definition DomOld (n : Num I) : Prop := exists t, readP t = Some n.
Definition DomR3 (n : Num I) : Prop :=
  DomOld n /\ (intForm I (show I n) = true -> safe I n = true).
Definition RTnum (D : Num I -> Prop) : Prop := forall n, D n -> readP (show I n) = Some n.
Definition Hole (n : Num I) : Prop :=
  DomOld n /\ intForm I (show I n) = true /\ safe I n = false.

Lemma readP_show : forall n,
  readP (show I n) = gate (intForm I (show I n) && negb (safe I n)) n.
Proof. intros n. unfold readP. now rewrite show_val. Qed.

Lemma hole_refused : forall n, Hole n -> readP (show I n) = None.
Proof. intros n [_ [Hi Hs]]. rewrite readP_show, Hi, Hs. reflexivity. Qed.

(* Row 71. *)
Theorem hole_breaks_rt : forall n, Hole n -> ~ RTnum DomOld.
Proof.
  intros n H R. pose proof (R n (proj1 H)) as E. rewrite (hole_refused n H) in E. discriminate E.
Qed.

(* Row 72. *)
Theorem r3_rt : RTnum DomR3.
Proof.
  intros n [_ R]. rewrite readP_show. destruct (intForm I (show I n)); [|reflexivity].
  now rewrite (R eq_refl).
Qed.

(* Row 73. *)
Theorem r3_excludes_hole : forall n, Hole n -> ~ DomR3 n.
Proof. intros n [_ [Hi Hs]] [_ R]. rewrite (R Hi) in Hs. discriminate Hs. Qed.

(* Row 74. *)
Theorem r3_maximal : forall n, DomOld n -> readP (show I n) = Some n -> DomR3 n.
Proof.
  intros n D E. split; [exact D|]. intros Hi. destruct (safe I n) eqn:Hs; [reflexivity|].
  rewrite hole_refused in E; [discriminate E | now repeat split].
Qed.

Definition domR3B (n : Num I) : bool := if intForm I (show I n) then safe I n else true.

(* Row 77. *)
Theorem domR3B_sound : forall n, domR3B n = true -> DomR3 n.
Proof.
  intros n H. unfold domR3B in H.
  assert (R : intForm I (show I n) = true -> safe I n = true).
  { intros Hi. now rewrite Hi in H. }
  split; [|exact R]. exists (show I n). rewrite readP_show.
  destruct (intForm I (show I n)); [|reflexivity]. now rewrite (R eq_refl).
Qed.

(* Row 78. *)
Theorem domR3B_complete : forall n, DomR3 n -> domR3B n = true.
Proof. intros n [_ R]. unfold domR3B. destruct (intForm I (show I n)); auto. Qed.
End Profile.

(* The toy interface, in which the hole exists. *)
Inductive numeral : Type := intTok (n : nat) | expTok (n : nat).
Definition toy : num_iface :=
  {| Num := nat; Tok := numeral;
     val := fun t => match t with intTok n => Some n | expTok n => Some n end;
     intForm := fun t => match t with intTok _ => true | expTok _ => false end;
     safe := fun n => n <=? 3; show := intTok; show_val := fun n => eq_refl |}.

Lemma toy_hole : Hole toy 4.
Proof. split; [now exists (expTok 4) | split; reflexivity]. Qed.
(* Row 75. *)
Theorem toy_old_not_closed : ~ RTnum toy (DomOld toy).
Proof. exact (hole_breaks_rt toy 4 toy_hole). Qed.
(* Row 76. *)
Theorem toy_r3_closed : RTnum toy (DomR3 toy).
Proof. exact (r3_rt toy). Qed.

(* ------------------------------------------------------------------ *)
(* Decidable equality of value trees, given one on the leaves.         *)

Fixpoint eqKey (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.eqb x y && eqKey a' b'
  | _, _ => false
  end.
Lemma eqKey_spec : forall a b, eqKey a b = true <-> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b]; simpl; try (split; congruence).
  rewrite andb_true_iff, Nat.eqb_eq, IH. split; [intros [-> ->]; reflexivity|].
  intros E. injection E. auto.
Qed.

Section ValueEq.
Variable A : Type.
Variable eqA : A -> A -> bool.
Hypothesis eqA_sound : forall a b, eqA a b = true -> a = b.
Hypothesis eqA_refl : forall a, eqA a a = true.

Fixpoint eqV (v w : value A) {struct v} : bool :=
  match v, w with
  | VNull _, VNull _ => true
  | VBool _ a, VBool _ b => Bool.eqb a b
  | VNum _ a, VNum _ b => eqA a b
  | VStr _ s, VStr _ t => eqKey s t
  | VArr _ vs, VArr _ ws =>
      (fix go (l r : list (value A)) : bool :=
         match l, r with
         | [], [] => true
         | x :: l', y :: r' => eqV x y && go l' r'
         | _, _ => false
         end) vs ws
  | VObj _ ms, VObj _ ns =>
      (fix go (l r : list (key * value A)) : bool :=
         match l, r with
         | [], [] => true
         | (k, x) :: l', (j, y) :: r' => eqKey k j && (eqV x y && go l' r')
         | _, _ => false
         end) ms ns
  | _, _ => false
  end.

Lemma eqV_sound : forall v w, eqV v w = true -> v = w.
Proof.
  apply (value_ind' A (fun v => forall w, eqV v w = true -> v = w));
    try (intros; destruct w; simpl in *; congruence).
  - intros b [| | | | |] H; simpl in H; try discriminate H.
    apply Bool.eqb_prop in H. now subst.
  - intros n [| | | | |] H; simpl in H; try discriminate H. f_equal. now apply eqA_sound.
  - intros s [| | | | |] H; simpl in H; try discriminate H. f_equal. now apply eqKey_spec.
  - intros vs IH [| | | |ws|] H; try discriminate H. f_equal. revert ws H.
    induction IH as [|x vs Hx _ IHv]; intros [|y ws] H; simpl in H; try discriminate H;
      [reflexivity|].
    apply andb_true_iff in H. destruct H as [H1 H2]. f_equal; [now apply Hx | now apply IHv].
  - intros ms IH [| | | | |ns] H; try discriminate H. f_equal. revert ns H.
    induction IH as [|[k x] ms Hx _ IHm]; intros [|[j y] ns] H; simpl in H; try discriminate H;
      [reflexivity|].
    apply andb_true_iff in H. destruct H as [H1 H2].
    apply andb_true_iff in H2. destruct H2 as [H2 H3].
    apply eqKey_spec in H1. apply Hx in H2. simpl in H2. apply IHm in H3. now subst.
Qed.

Lemma eqV_refl : forall v, eqV v v = true.
Proof.
  apply (value_ind' A (fun v => eqV v v = true)); intros; simpl; auto.
  - apply Bool.eqb_reflx.
  - now apply eqKey_spec.
  - induction H as [|x vs Hx _ IHv]; [reflexivity|]. now rewrite Hx, IHv.
  - induction H as [|[k x] ms Hx _ IHm]; [reflexivity|]. simpl in Hx.
    rewrite Hx, IHm. now rewrite (proj2 (eqKey_spec k k) eq_refl).
Qed.
End ValueEq.

(* ------------------------------------------------------------------ *)
(* Lifting to value trees.                                             *)

Definition ap2 {A B C : Type} (f : A -> B -> C) (a : option A) (b : option B) : option C :=
  match a, b with Some x, Some y => Some (f x y) | _, _ => None end.

Section Lift.
Variable I : num_iface.
Notation vn := (value (Num I)).
Notation vt := (value (Tok I)).

Fixpoint printV (v : vn) : vt :=
  match v with
  | VNull _ => VNull _
  | VBool _ b => VBool _ b
  | VNum _ n => VNum _ (show I n)
  | VStr _ s => VStr _ s
  | VArr _ vs => VArr _ (map printV vs)
  | VObj _ ms => VObj _ (map (fun p => match p with (k, w) => (k, printV w) end) ms)
  end.

Fixpoint parseV (v : vt) : option vn :=
  match v with
  | VNull _ => Some (VNull _)
  | VBool _ b => Some (VBool _ b)
  | VNum _ t => option_map (VNum _) (readP I t)
  | VStr _ s => Some (VStr _ s)
  | VArr _ vs => option_map (VArr _)
      (fold_right (fun w a => ap2 cons (parseV w) a) (Some []) vs)
  | VObj _ ms => option_map (VObj _)
      (fold_right (fun p a => match p with
         (k, w) => ap2 (fun x xs => (k, x) :: xs) (parseV w) a end) (Some []) ms)
  end.

(* Every number leaf satisfies P. *)
Inductive AllNum (P : Num I -> Prop) : vn -> Prop :=
| AN_null : AllNum P (VNull _)
| AN_bool b : AllNum P (VBool _ b)
| AN_num n : P n -> AllNum P (VNum _ n)
| AN_str s : AllNum P (VStr _ s)
| AN_arr vs : Forall (AllNum P) vs -> AllNum P (VArr _ vs)
| AN_obj ms : Forall (fun m => AllNum P (snd m)) ms -> AllNum P (VObj _ ms).

(* Row 79. *)
Theorem value_rt : forall v, AllNum (DomR3 I) v -> parseV (printV v) = Some v.
Proof.
  apply (value_ind' (Num I) (fun v => AllNum (DomR3 I) v -> parseV (printV v) = Some v));
    try (intros; reflexivity).
  - intros n H. inversion H; subst. simpl. now rewrite r3_rt.
  - intros vs IH H. inversion H as [| | | |? F|]; subst. simpl.
    replace (fold_right _ _ _) with (Some vs); [reflexivity|]. symmetry. clear H.
    induction IH as [|x vs Hx _ IHv]; [reflexivity|]. inversion F; subst. simpl.
    now rewrite Hx, IHv.
  - intros ms IH H. inversion H as [| | | | |? F]; subst. simpl.
    replace (fold_right _ _ _) with (Some ms); [reflexivity|]. symmetry. clear H.
    induction IH as [|[k x] ms Hx _ IHm]; [reflexivity|]. inversion F; subst. simpl in *.
    now rewrite Hx, IHm.
Qed.

Lemma parse_hole : forall n, Hole I n -> parseV (printV (VNum _ n)) = None.
Proof. intros n H. simpl. now rewrite hole_refused. Qed.

(* Row 80. *)
Theorem value_rt_old_fails : forall n, Hole I n ->
  ~ (forall v, AllNum (DomOld I) v -> parseV (printV v) = Some v).
Proof.
  intros n H R. pose proof (R (VNum _ n) (AN_num _ n (proj1 H))) as E.
  rewrite (parse_hole n H) in E. discriminate E.
Qed.

(* Row 81. *)
Theorem allnum_canon : forall P v, AllNum P v -> AllNum P (canon _ v).
Proof.
  intros P. apply (value_ind' (Num I) (fun v => AllNum P v -> AllNum P (canon _ v)));
    try (intros; assumption).
  - intros vs IH H. inversion H as [| | | |? F|]; subst. simpl. constructor.
    rewrite Forall_map. rewrite Forall_forall in *. auto.
  - intros ms IH H. inversion H as [| | | | |? F]; subst. rewrite canon_obj. constructor.
    eapply Forall_perm; [apply isort_perm|]. rewrite Forall_map.
    rewrite Forall_forall in *. intros [k w] Hx. exact (IH _ Hx (F _ Hx)).
Qed.

Fixpoint allB (v : vn) : bool :=
  match v with
  | VNum _ n => domR3B I n
  | VArr _ vs => forallb allB vs
  | VObj _ ms => forallb (fun p => match p with (_, w) => allB w end) ms
  | _ => true
  end.

(* Row 85. *)
Theorem allB_sound : forall v, allB v = true -> AllNum (DomR3 I) v.
Proof.
  apply (value_ind' (Num I) (fun v => allB v = true -> AllNum (DomR3 I) v));
    try (intros; constructor; fail).
  - intros n H. constructor. now apply domR3B_sound.
  - intros vs IH H. simpl in H. constructor. rewrite forallb_forall in H.
    rewrite Forall_forall in *. auto.
  - intros ms IH H. simpl in H. constructor. rewrite forallb_forall in H.
    rewrite Forall_forall in *. intros [k w] Hx. exact (IH _ Hx (H _ Hx)).
Qed.

(* Row 86. *)
Theorem allB_complete : forall v, AllNum (DomR3 I) v -> allB v = true.
Proof.
  apply (value_ind' (Num I) (fun v => AllNum (DomR3 I) v -> allB v = true));
    try (intros; reflexivity).
  - intros n H. inversion H; subst. now apply domR3B_complete.
  - intros vs IH H. inversion H as [| | | |? F|]; subst. simpl. apply forallb_forall.
    rewrite Forall_forall in *. auto.
  - intros ms IH H. inversion H as [| | | | |? F]; subst. simpl. apply forallb_forall.
    rewrite Forall_forall in *. intros [k w] Hx. exact (IH _ Hx (F _ Hx)).
Qed.

(* The I-JSON profile as a format. *)
Definition ProfileFormat : format :=
  {| Bytes := vt; V := vn; parse := parseV; print := printV; norm := canon _;
     Dom := AllNum (DomR3 I) |}.

Lemma profile_normidem : NIdem ProfileFormat.
Proof. exact (canon_idem (Num I)). Qed.
Lemma profile_domclosed : DomClosed ProfileFormat.
Proof. exact (allnum_canon (DomR3 I)). Qed.

(* Row 82. *)
Theorem profile_roundtrip : RT ProfileFormat.
Proof. intros v D. apply value_rt. now apply allnum_canon. Qed.

(* Row 83. *)
Theorem profile_closure : forall v, AllNum (DomR3 I) v ->
  Canonical ProfileFormat (cf ProfileFormat v).
Proof.
  exact (closure ProfileFormat profile_normidem profile_roundtrip profile_domclosed).
Qed.

(* Row 87. *)
Theorem profile_gate_closure : forall tokEq : Tok I -> Tok I -> bool,
  (forall a b, tokEq a b = true -> a = b) -> (forall a, tokEq a a = true) ->
  CanonicalGate ProfileFormat (checkRef ProfileFormat allB (eqV (Tok I) tokEq)).
Proof.
  intros tokEq Snd Rfl. apply gate_closure.
  - exact allB_sound.
  - exact allB_complete.
  - exact (eqV_sound _ tokEq Snd).
  - exact (eqV_refl _ tokEq Rfl).
  - exact profile_normidem.
  - exact profile_roundtrip.
  - exact profile_domclosed.
Qed.

(* Row 84. *)
Theorem old_closure_fails : forall n, Hole I n ->
  ~ (exists w, parseV (cf ProfileFormat (VNum _ n)) = Some w).
Proof.
  intros n H [w E].
  change (parseV (printV (VNum _ n)) = Some w) in E.
  rewrite (parse_hole n H) in E. discriminate E.
Qed.
End Lift.

(* ------------------------------------------------------------------ *)
(* A second witness: a partial parser and a proper domain.             *)

Definition tokEq (a b : numeral) : bool :=
  match a, b with
  | intTok x, intTok y => Nat.eqb x y
  | expTok x, expTok y => Nat.eqb x y
  | _, _ => false
  end.
Lemma tokEq_sound : forall a b, tokEq a b = true -> a = b.
Proof.
  intros [x|x] [y|y] H; simpl in H; try discriminate H; apply Nat.eqb_eq in H; now subst.
Qed.
Lemma tokEq_refl : forall a, tokEq a a = true.
Proof. intros [x|x]; apply Nat.eqb_refl. Qed.

Notation TF := (ProfileFormat toy).
Definition toy_check : value numeral -> bool :=
  checkRef TF (allB toy) (eqV numeral tokEq).

(* Row 88. *)
Theorem toy_gate : CanonicalGate TF toy_check.
Proof. exact (profile_gate_closure toy tokEq tokEq_sound tokEq_refl). Qed.

(* Row 89. *)
Theorem toy_tv_in_dom : TVal TF toy_check (VNum _ (expTok 2)) (VNum _ (intTok 2)).
Proof.
  apply (tv_complete _ _ (parse TF) (print TF) (norm TF) (Dom TF) toy_check
           (profile_normidem toy) (profile_roundtrip toy) (proj2 toy_gate)
           (VNum numeral (expTok 2)) (VNum nat 2)).
  - reflexivity.
  - constructor. now apply domR3B_sound.
Qed.

(* Row 90. *)
Theorem toy_tv_refused : forall o, ~ TVal TF toy_check (VNum _ (intTok 4)) o.
Proof. intros o [[v [E _]] _]. discriminate E. Qed.

(* Row 91. *)
Theorem toy_tv_outside_dom : forall o, ~ TVal TF toy_check (VNum _ (expTok 4)) o.
Proof.
  intros o [[v [E D]] _]. simpl in E. injection E as <-.
  inversion D as [| |? [_ R]| | |]; subst. discriminate (R eq_refl).
Qed.

(* Row 92. *)
Theorem toy_check_noncanonical : toy_check (VNum _ (expTok 2)) = false.
Proof. reflexivity. Qed.
(* Row 93. *)
Theorem toy_check_canonical : toy_check (VNum _ (intTok 2)) = true.
Proof. reflexivity. Qed.
