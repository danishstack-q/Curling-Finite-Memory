From Curling Require Import Base.

(** A square contained in the first half copies to the second half.
    Thus every square at the midpoint must start before the outer square. *)
Local Lemma crossParent (a : Word) (m e p : nat) :
  Cross a m e -> PowEnd a e 2 p -> m <= e-p ->
  Cross a (e-2*p) (e-p).
Proof.
  intros cross [_ [fit per]] late q [pos [fit' per']].
  apply Nat.lt_nge. intro inside.
  assert (copied : PowEnd a e 2 q).
  { split; [exact pos|]. split; [lia|].
    intros i lo hi.
    pose proof (per (i-p) ltac:(lia) ltac:(lia)) as l.
    pose proof (per (i-p+q) ltac:(lia) ltac:(lia)) as r.
    replace (i-p+p) with i in l by lia.
    replace (i-p+q+p) with (i+q) in r by lia.
    rewrite <- l, <- r. apply per'; lia. }
  specialize (cross q copied). lia.
Qed.

(** Overlapping squares with the same midpoint induce a square there
    whose period is the difference between their periods. *)
Local Lemma midpointSquare (a : Word) (e f p q : nat) :
  PowEnd a e 2 p -> PowEnd a f 2 q ->
  e-p = f-q -> p < q -> q <= 2*p ->
  PowEnd a (f-q) 2 (q-p).
Proof.
  intros [_ [fit per]] [_ [fit' per']] mid lt near.
  split; [lia|]. split; [lia|]. intros i lo hi.
  transitivity (a (i+q)).
  - apply per'; lia.
  - symmetry. replace (i+q) with (i+(q-p)+p) by lia.
    apply per; lia.
Qed.

(** At a sufficiently late midpoint the shorter period would force
    a square contained in the first half of the longer one. *)
Local Lemma midpointUnique (a : Word) (m e f p q : nat) :
  PowEnd a e 2 p -> PowEnd a f 2 q -> Cross a m e -> Cross a m f ->
  e-p = f-q -> 2*m <= e-p -> e = f.
Proof.
  intros c c' he hf mid late.
  pose proof (proj1 (proj2 c)) as fit.
  pose proof (proj1 (proj2 c')) as fit'.
  pose proof (he p c) as left.
  pose proof (hf q c') as right.
  destruct (Nat.lt_trichotomy p q) as [lt|[eq|gt]].
  - pose proof (midpointSquare a e f p q c c' mid lt ltac:(lia)) as small.
    pose proof (crossParent a m f q hf c' ltac:(lia) _ small). lia.
  - lia.
  - pose proof (midpointSquare a f e q p c' c (eq_sym mid) gt ltac:(lia)) as small.
    pose proof (crossParent a m e p he c ltac:(lia) _ small). lia.
Qed.

(** Passing from an endpoint to its midpoint lowers the cut by one. *)
Local Lemma countChildren (a : Word) (n k m b : nat) :
  1 <= n -> IsCurl a n -> Free a n -> n <= k -> S m <= k ->
  AtMost b (fun t => 2*k <= t /\ Cross a m t) ->
  AtMost b (fun e => 4*k <= e /\ Cross a (S m) e).
Proof.
  intros hn H free hk hm parents.
  refine (countImages _ _ _
    (fun t e => 2*k <= t /\ Cross a (S m) e /\
                exists p, PowEnd a e 2 p /\ e-p = t) parents _ _).
  - intros t e f [late [he [p [c ep]]]] [_ [hf [q [c' fq]]]].
    exact (midpointUnique a (S m) e f p q c c' he hf ltac:(lia) ltac:(lia)).
  - intros e [late he].
    destruct (squareAt a n hn H free e ltac:(lia)) as [p c].
    pose proof (proj1 (proj2 c)) as fit.
    pose proof (he p c) as start.
    exists (e-p). split.
    + split; [lia|]. intros q small.
      pose proof (crossParent a (S m) e p he c ltac:(lia) q small). lia.
    + split; [lia|]. split; [exact he|]. exists p. now split.
Qed.

(** Each step adds at most the endpoints in [2*k, 4*k). *)
Local Lemma countSquares (a : Word) (n k m : nat) :
  1 <= n -> IsCurl a n -> Free a n -> n <= k -> m <= k ->
  AtMost (m*(2*k)) (fun e => 2*k <= e /\ Cross a m e).
Proof.
  intros hn H free hk. induction m as [|m IH]; intros hm xs nd all.
  - destruct xs as [|e xs]; [apply Nat.le_refl|].
    apply Forall_cons_iff in all. destruct all as [[late he] _].
    destruct (squareAt a n hn H free e ltac:(lia)) as [p c].
    specialize (he p c). lia.
  - rewrite Forall_forall in all.
    rewrite Nat.mul_succ_l, <- (filter_length (Nat.leb (4*k)) xs).
    apply Nat.add_le_mono.
    + apply (countChildren a n k m _ hn H free hk hm (IH ltac:(lia))).
      * now apply NoDup_filter.
      * apply Forall_forall. intros e hit.
        apply filter_In in hit. destruct hit as [mem late].
        split; [now apply Nat.leb_le|exact (proj2 (all e mem))].
    + rewrite <- (length_seq (2*k) (2*k)).
      apply NoDup_incl_length; [now apply NoDup_filter|].
      intros e hit. apply filter_In in hit. destruct hit as [mem early].
      apply Bool.negb_true_iff, Nat.leb_gt in early.
      apply in_seq. split; [exact (proj1 (all e mem))|lia].
Qed.

Theorem lateSquares (a : Word) (n k : nat) :
  1 <= n -> IsCurl a n -> Free a n -> n <= k ->
  AtMost ((k-1)*(2*k)) (fun e => 4*k <= e /\ Cross a k e).
Proof.
  intros hn H free hk.
  pose proof (countSquares a n k (k-1) hn H free hk ltac:(lia)) as parents.
  pose proof (countChildren a n k (k-1) _ hn H free hk ltac:(lia) parents) as late.
  replace (S (k-1)) with k in late by lia. exact late.
Qed.

Print Assumptions lateSquares.
