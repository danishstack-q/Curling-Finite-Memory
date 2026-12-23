From Stdlib Require Export Arith Lia List.
Import ListNotations.

(** Positions start at zero. The end of a power is exclusive. *)
Definition Word := nat -> nat.

Definition PowEnd (a : Word) (e k p : nat) : Prop :=
  1 <= p /\ k*p <= e /\
  forall i, e-k*p <= i -> i+p < e -> a i = a (i+p).

Definition IsCurl (a : Word) (n : nat) : Prop :=
  forall e, n <= e ->
    (exists p, PowEnd a e (a e) p) /\
    (forall k p, PowEnd a e k p -> k <= a e).

Definition Free (a : Word) (n : nat) : Prop :=
  forall e, n <= e -> a e <> 1.

Definition ReachBack (a : Word) (k j : nat) : Prop :=
  ~ exists p, PowEnd a (k+j) (a (k+j)) p /\ a (k+j)*p <= j.

Definition AtMost (bound : nat) (P : nat -> Prop) : Prop :=
  forall xs : list nat, NoDup xs -> Forall P xs -> length xs <= bound.

Definition Cross (a : Word) (m e : nat) : Prop :=
  forall p, PowEnd a e 2 p -> e-2*p < m.

Lemma lowerPower (a : Word) (e k l p : nat) :
  PowEnd a e k p -> l <= k -> PowEnd a e l p.
Proof.
  intros [hp [fit per]] le. split; [assumption|].
  assert (l*p <= k*p) by (apply Nat.mul_le_mono_r; assumption).
  split; [lia|]. intros i lo hi. apply per; lia.
Qed.

Lemma ge_two (a : Word) (n : nat) :
  1 <= n -> IsCurl a n -> Free a n -> forall e, n <= e -> 2 <= a e.
Proof.
  intros hn H free e he. specialize (free e he).
  assert (1 <= a e).
  { apply (proj2 (H e he) 1 1). unfold PowEnd. repeat split; intros; lia. }
  lia.
Qed.

Lemma squareAt (a : Word) (n : nat) :
  1 <= n -> IsCurl a n -> Free a n -> forall e, n <= e -> exists p, PowEnd a e 2 p.
Proof.
  intros hn H free e he. destruct (proj1 (H e he)) as [p pow].
  exists p. exact (lowerPower a e (a e) 2 p pow (ge_two a n hn H free e he)).
Qed.

(** Choose a source for each element of a finite list. Uniqueness of
    the image ensures that distinct elements get distinct sources. *)
Lemma countImages (b : nat) (P Q : nat -> Prop) (R : nat -> nat -> Prop) :
  AtMost b P ->
  (forall t e f, R t e -> R t f -> e = f) ->
  (forall e, Q e -> exists t, P t /\ R t e) ->
  AtMost b Q.
Proof.
  intros bound unique source xs nd all.
  assert (lift : exists ts, length ts = length xs /\ NoDup ts /\ Forall P ts /\
                    forall t, In t ts -> exists e, In e xs /\ R t e).
  { induction nd as [|e xs fresh nd IH].
    - exists nil. repeat split; try constructor. intros t ht. inversion ht.
    - apply Forall_cons_iff in all. destruct all as [he rest].
      destruct (source e he) as [t [pt edge]].
      destruct (IH rest) as [ts [len [distinct [valid back]]]].
      exists (t :: ts). split; [simpl; now rewrite len|].
      split.
      + constructor; [|exact distinct].
        intro hit. destruct (back t hit) as [f [hf edge']].
        apply fresh. rewrite (unique t e f edge edge'). exact hf.
      + split; [now constructor|].
        intros u [eq|hit].
        * subst u. exists e. split; [now left|exact edge].
        * destruct (back u hit) as [f [hf r]].
          exists f. split; [now right|exact r]. }
  destruct lift as [ts [len [distinct [valid _]]]].
  rewrite <- len. exact (bound ts distinct valid).
Qed.
