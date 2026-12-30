(* SPDX-License-Identifier: MPL-2.0 *)
(* Rocq leg (route: re-proved) of KyqMeasure.agda, rows 21 to 32 of the spine
   census: 12 of 12.  Definitions of values and canon are those of KyqSpine.v.

   Correspondence choices: a measure is a record of its operations, as in
   Agda; max is Nat.max and the budget comparison is Nat.leb. *)

From Coq Require Import List Bool Arith Lia.
Import ListNotations.
From KyqProofs Require Import KyqSpine.

Section MeasureS.
Variable Num : Type.
Notation value := (value Num).
Notation canon := (canon Num).

Record measure : Type := {
  op : nat -> nat -> nat;
  e : nat;
  op_swap : forall a b c, op a (op b c) = op b (op a c);
  mnull : nat;
  mbool : bool -> nat;
  mnum : Num -> nat;
  mstr : list nat -> nat;
  mkey : key -> nat;
  box : nat -> nat }.

Section Measured.
Variable M : measure.

Fixpoint m (v : value) : nat :=
  match v with
  | VNull _ => mnull M
  | VBool _ b => mbool M b
  | VNum _ n => mnum M n
  | VStr _ s => mstr M s
  | VArr _ vs => box M (fold_right (fun w a => op M (m w) a) (e M) vs)
  | VObj _ ms => box M (fold_right
      (fun p a => op M (match p with (k, w) => op M (mkey M k) (m w) end) a) (e M) ms)
  end.

Definition mm (p : key * value) : nat :=
  match p with (k, w) => op M (mkey M k) (m w) end.
Definition mO (ms : list (key * value)) : nat :=
  fold_right (fun p a => op M (mm p) a) (e M) ms.

Lemma mO_insert : forall p ms, mO (insert value p ms) = op M (mm p) (mO ms).
Proof.
  intros p ms. induction ms as [|n ms IH]; [reflexivity|]. simpl insert.
  destruct (leq (fst p) (fst n)); [reflexivity|].
  change (op M (mm n) (mO (insert value p ms)) = op M (mm p) (op M (mm n) (mO ms))).
  rewrite IH. apply op_swap.
Qed.

Lemma mO_isort : forall ms, mO (isort value ms) = mO ms.
Proof.
  induction ms as [|p ms IH]; [reflexivity|]. simpl isort.
  rewrite mO_insert, IH. reflexivity.
Qed.

(* Row 21. *)
Theorem canon_measure : forall v, m (canon v) = m v.
Proof.
  apply (value_ind' Num (fun v => m (canon v) = m v)); try (intros; reflexivity).
  - intros vs IH. simpl. f_equal. induction IH as [|x vs H _ IHv]; [reflexivity|].
    simpl. now rewrite H, IHv.
  - intros ms IH. rewrite canon_obj.
    change (box M (mO (isort value (map (canonM Num) ms))) = box M (mO ms)).
    f_equal. rewrite mO_isort. induction IH as [|[k w] ms H _ IHm]; [reflexivity|].
    simpl in *. now rewrite H, IHm.
Qed.
End Measured.

(* UTF-8 length of a string given as UTF-16 code units. *)
Definition isHigh (u : nat) : bool := (55296 <=? u) && (u <=? 56319).
Definition isLow (u : nat) : bool := (56320 <=? u) && (u <=? 57343).
Fixpoint utf8 (s : list nat) : nat :=
  match s with
  | [] => 0
  | u :: s' =>
      match s' with
      | [] => if u <=? 127 then 1 else if u <=? 2047 then 2 else 3
      | w :: us =>
          if u <=? 127 then 1 + utf8 s'
          else if u <=? 2047 then 2 + utf8 s'
          else if isHigh u && isLow w then 4 + utf8 us
          else 3 + utf8 s'
      end
  end.

Lemma max_swap : forall a b c, Nat.max a (Nat.max b c) = Nat.max b (Nat.max a c).
Proof. intros. lia. Qed.
Lemma add_swap : forall a b c, a + (b + c) = b + (a + c).
Proof. intros. lia. Qed.

Definition depthM : measure :=
  {| op := Nat.max; e := 0; op_swap := max_swap; mnull := 0; mbool := fun _ => 0;
     mnum := fun _ => 0; mstr := fun _ => 0; mkey := fun _ => 0; box := S |}.
Definition nodesM : measure :=
  {| op := Nat.add; e := 0; op_swap := add_swap; mnull := 1; mbool := fun _ => 1;
     mnum := fun _ => 1; mstr := fun _ => 1; mkey := fun _ => 0; box := S |}.
Definition bytesM : measure :=
  {| op := Nat.add; e := 0; op_swap := add_swap; mnull := 0; mbool := fun _ => 0;
     mnum := fun _ => 0; mstr := utf8; mkey := utf8; box := fun n => n |}.

Definition depth : value -> nat := m depthM.
Definition nodes : value -> nat := m nodesM.
Definition bytes : value -> nat := m bytesM.

(* Row 22. *)
Theorem canon_depth : forall v, depth (canon v) = depth v.
Proof. exact (canon_measure depthM). Qed.
(* Row 23. *)
Theorem canon_nodes : forall v, nodes (canon v) = nodes v.
Proof. exact (canon_measure nodesM). Qed.
(* Row 24. *)
Theorem canon_bytes : forall v, bytes (canon v) = bytes v.
Proof. exact (canon_measure bytesM). Qed.

(* Row 27. *)
Theorem depth_scalar : depth (VNull Num) = 0. Proof. reflexivity. Qed.
(* Row 28. *)
Theorem depth_empty : depth (VArr Num []) = 1. Proof. reflexivity. Qed.
(* Row 29. *)
Theorem depth_leaf_free : depth (VArr Num [VNull Num]) = 1. Proof. reflexivity. Qed.
(* Row 30. *)
Theorem depth_nested : depth (VArr Num [VArr Num [VNull Num]]) = 2. Proof. reflexivity. Qed.
(* Row 31. *)
Theorem nodes_keys_excluded : nodes (VObj Num [([1; 2], VStr Num [3; 4])]) = 2.
Proof. reflexivity. Qed.
(* Row 32. *)
Theorem bytes_keys_included : bytes (VObj Num [([65], VStr Num [66; 67])]) = 3.
Proof. reflexivity. Qed.

Record budget : Type := { maxDepth : nat; maxNodes : nat; maxBytes : nat }.
Inductive budget_code : Type := depth_exceeded | nodes_exceeded | bytes_exceeded.
Definition verdictOf (b : budget) (d n s : nat) : option budget_code :=
  if d <=? maxDepth b then
    if n <=? maxNodes b then
      if s <=? maxBytes b then None else Some bytes_exceeded
    else Some nodes_exceeded
  else Some depth_exceeded.
Definition verdict (b : budget) (v : value) : option budget_code :=
  verdictOf b (depth v) (nodes v) (bytes v).
Definition Within (b : budget) (v : value) : Prop := verdict b v = None.

(* Row 25. *)
Theorem verdict_canon : forall b v, verdict b (canon v) = verdict b v.
Proof. intros b v. unfold verdict. now rewrite canon_depth, canon_nodes, canon_bytes. Qed.
(* Row 26. *)
Theorem within_canon : forall b v, Within b v -> Within b (canon v).
Proof. intros b v W. unfold Within. now rewrite verdict_canon. Qed.
End MeasureS.
