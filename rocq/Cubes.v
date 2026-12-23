From Curling Require Import Base.

Module CubeProof.
Section WithWord.
Variable a : Word.
Variable n : nat.
Hypothesis H : IsCurl a n.
Hypothesis window : forall b, exists j, b <= j /\ j < b+n /\ a j = 2.
Hypothesis blocks : forall b c len, 2*n <= b -> 2*n <= c ->
  a b = 2 -> a c = 2 ->
  (forall i, i < len -> a (b+1+i) <> 2) ->
  (forall i, i < len -> a (c+1+i) <> 2) ->
  forall i, i < len -> a (b+1+i) = a (c+1+i).

(** The last 2 before the exclusive end e is d letters back. *)
Definition LastTwo (e d : nat) : Prop :=
  1 <= d /\ d <= n /\ 2*n <= e-d /\ a (e-d) = 2 /\
  forall i, i < d-1 -> a (e-d+1+i) <> 2.

Lemma lastTwoExists (e : nat) : 3*n <= e -> exists d, LastTwo e d.
Proof.
  intro late.
  (* Scan backwards, keeping the first hit or certifying the scanned suffix. *)
  assert (scan : forall m, m <= n ->
    (exists d, LastTwo e d) \/ (forall j, e-m <= j -> j < e -> a j <> 2)).
  { induction m as [|m IH]; intro bound.
    - right. intros j lo hi. lia.
    - destruct (IH ltac:(lia)) as [hit|miss]; [now left|].
      destruct (Nat.eq_dec (a (e-S m)) 2) as [two|other].
      + left. exists (S m). unfold LastTwo. repeat split; try lia.
        intros i hi. apply miss; lia.
      + right. intros j lo hi. destruct (Nat.eq_dec j (e-S m)) as [->|ne].
        * exact other.
        * apply miss; lia. }
  destruct (scan n (Nat.le_refl n)) as [hit|miss]; [exact hit|].
  destruct (window (e-n)) as [j [lo [hi two]]].
  exfalso. exact (miss j lo ltac:(lia) two).
Qed.

Lemma agree (e f d : nat) : LastTwo e d -> LastTwo f d ->
  forall i, i < d -> a (e-d+i) = a (f-d+i).
Proof.
  intros [_ [_ [le [te fe]]]] [_ [_ [lf [tf ff]]]] [|i] hi.
  - now rewrite !Nat.add_0_r, te, tf.
  - replace (e-d+S i) with (e-d+1+i) by lia.
    replace (f-d+S i) with (f-d+1+i) by lia.
    apply (blocks _ _ (d-1) le lf te tf fe ff). lia.
Qed.

(** The first and last copies of a cube have the same suffix. *)
Lemma rootSuffix (s p d i : nat) : PowEnd a (s+3*p) 3 p ->
  d <= p -> i < d -> a (s+p-d+i) = a (s+3*p-d+i).
Proof.
  intros [_ [_ per]] fit hi.
  transitivity (a (s+p-d+i+p)).
  - apply per; lia.
  - replace (s+3*p-d+i) with (s+p-d+i+p+p) by lia.
    apply per; lia.
Qed.

(** If the periods were closer, the difference q-p would give a cube
    immediately before a 2 in the last copy of the shorter cube. *)
Lemma cubeSpacing (s p q d : nat) :
  PowEnd a (s+3*p) 3 p -> PowEnd a (s+3*q) 3 q -> p < q ->
  LastTwo (s+3*p) d -> d <= p -> 3*p <= 2*q.
Proof.
  intros [_ [_ per]] [_ [_ per']] lt [pos [_ [late [two _]]]] fit.
  destruct (le_dec (3*p) (2*q)) as [gap|close]; [exact gap|].
  assert (atTwo : PowEnd a (s+3*p-d) 3 (q-p)).
  { split; [lia|]. split; [lia|]. intros i lo hi.
    destruct (lt_dec i (s+p)) as [early|later].
    - transitivity (a (i+q)).
      + apply per'; lia.
      + symmetry. replace (i+q) with (i+(q-p)+p) by lia. apply per; lia.
    - transitivity (a (i-p)).
      + symmetry. rewrite (per (i-p) ltac:(lia) ltac:(lia)). f_equal. lia.
      + replace (i+(q-p)) with (i-p+q) by lia. apply per'; lia. }
  pose proof (proj2 (H (s+3*p-d) ltac:(lia)) 3 (q-p) atTwo). lia.
Qed.

(** Equal distances would let us shift the short cube by q and extend
    it d places to the left. The resulting cube would again precede a 2. *)
Lemma differentDistances (s p q d : nat) :
  PowEnd a (s+3*p) 3 p -> PowEnd a (s+3*q) 3 q -> p < q ->
  LastTwo (s+3*p) d -> LastTwo (s+3*q) d -> d <= p -> False.
Proof.
  intros c c' lt last last' fit.
  pose proof (cubeSpacing s p q d c c' lt last fit) as gap.
  pose proof last as [pos [_ [late [two _]]]].
  pose proof c as [hp [_ per]].
  pose proof c' as [_ [_ per']].
  assert (shiftTwo : a (s+q+3*p-d) = 2).
  { replace (s+q+3*p-d) with (s+3*p-d+q) by lia.
    rewrite <- (per' (s+3*p-d) ltac:(lia) ltac:(lia)). exact two. }
  assert (shifted : PowEnd a (s+q+3*p-d) 3 p).
  { split; [exact hp|]. split; [lia|]. intros i lo hi.
    transitivity (a (i+p-q)).
    - destruct (lt_dec i (s+q)) as [before|after].
      + (* The d positions just before s+q come from matching suffixes. *)
        set (j := i-(s+q-d)).
        assert (hj : j < d) by (unfold j; lia).
        replace i with (s+q-d+j) at 1 by (unfold j; lia).
        replace (i+p-q) with (s+p-d+j) by (unfold j; lia).
        transitivity (a (s+3*q-d+j)).
        * apply rootSuffix; [exact c'|lia|exact hj].
        * transitivity (a (s+3*p-d+j)).
          -- apply (agree _ _ _ last' last j hj).
          -- symmetry. apply rootSuffix; assumption.
      + transitivity (a (i-q)).
        * symmetry. rewrite (per' (i-q) ltac:(lia) ltac:(lia)). f_equal. lia.
        * replace (i+p-q) with (i-q+p) by lia. apply per; lia.
    - rewrite (per' (i+p-q) ltac:(lia) ltac:(lia)). f_equal. lia. }
  pose proof (proj2 (H (s+q+3*p-d) ltac:(lia)) 3 p shifted). lia.
Qed.

Definition Label (t e : nat) : Prop :=
  exists s p d, e = s+3*p /\ PowEnd a e 3 p /\ LastTwo e d /\ d <= p /\
                t = s*n+(d-1).

Lemma labelUnique (t e f : nat) : Label t e -> Label t f -> e = f.
Proof.
  intros [s [p [d [ee [c [last [fit te]]]]]]]
         [r [q [b [fe [c' [last' [fit' tf]]]]]]].
  pose proof last as [ld [ud _]]. pose proof last' as [lb [ub _]].
  assert (s = r) by nia. subst r. assert (d = b) by lia. subst b e f.
  destruct (Nat.lt_trichotomy p q) as [lt|[eq|gt]].
  - exfalso. exact (differentDistances s p q d c c' lt last last' fit).
  - now subst q.
  - exfalso. exact (differentDistances s q p d c' c gt last' last fit').
Qed.

(** At most [k*n] cubes of period at least [n] start before the cut [k]. *)
Theorem countCubes (k : nat) : 1 <= n ->
  AtMost (k*n) (fun e => exists p, n <= p /\ PowEnd a e 3 p /\ e-3*p < k).
Proof.
  intro hn.
  apply (countImages (k*n) (fun t => t < k*n) _ Label).
  - intros xs nd all. rewrite <- (length_seq (k*n) 0).
    apply NoDup_incl_length; [exact nd|]. intros t ht.
    apply in_seq. rewrite Forall_forall in all. specialize (all t ht). lia.
  - exact labelUnique.
  - intros e [p [big [c early]]]. pose proof (proj1 (proj2 c)) as fit.
    destruct (lastTwoExists e ltac:(lia)) as [d last].
    pose proof last as [ld [ud _]].
    exists ((e-3*p)*n+(d-1)). split; [nia|].
    exists (e-3*p), p, d.
    split; [lia|]. split; [exact c|]. split; [exact last|]. split; [lia|reflexivity].
Qed.

End WithWord.
End CubeProof.
