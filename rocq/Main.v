From Curling Require Import Base Windows Blocks Squares Cubes.

(** For a 1-free curling orbit with seed length [n] and any cut [k >= n], at
    most [(2k+n+1)k] later letters depend on the letters before the cut. *)

Theorem countReachBacks (a : Word) (n k : nat) :
  1 <= n -> IsCurl a n -> Free a n -> n <= k ->
  AtMost ((2*k+n+1)*k) (ReachBack a k).
Proof.
  intros hn H free hk xs nd all.
  rewrite Forall_forall in all.
  set (early := fun j => Nat.ltb j (3*k)).
  set (two := fun j => Nat.eqb (a (k+j)) 2).
  set (late := filter (fun j => negb (early j)) xs).
  (* What is known about a late reach-back. *)
  assert (facts : forall j, In j late ->
            4*k <= k+j /\
            (forall e p, e = k+j -> PowEnd a e (a e) p -> e - a e * p < k)).
  { intros j hj. apply filter_In in hj. destruct hj as [mem h].
    apply Bool.negb_true_iff in h. apply Nat.ltb_ge in h.
    split; [lia|]. intros e p -> c. pose proof (proj1 (proj2 c)) as fit.
    destruct (lt_dec (k+j - a (k+j) * p) k) as [lt|ge]; [exact lt|exfalso].
    apply (all j mem). exists p. split; [exact c|lia]. }
  assert (boundEarly : length (filter early xs) <= 3*k).
  { rewrite <- (length_seq (3*k) 0).
    apply NoDup_incl_length; [now apply NoDup_filter|].
    intros j hj. apply filter_In in hj. destruct hj as [_ h].
    apply Nat.ltb_lt in h. apply in_seq. lia. }
  assert (boundSquares : length (filter two late) <= (k-1)*(2*k)).
  { apply (countImages _ _ (fun j => 4*k <= k+j /\ Cross a k (k+j))
             (fun t j => t = k+j) (lateSquares a n k hn H free hk)).
    - intros. lia.
    - intros j [h c]. exists (k+j). auto.
    - apply NoDup_filter, NoDup_filter, nd.
    - apply Forall_forall. intros j hj. apply filter_In in hj.
      destruct hj as [mem t]. apply Nat.eqb_eq in t.
      destruct (facts j mem) as [h cross]. split; [exact h|].
      intros p sq. rewrite <- t. apply cross; [reflexivity|].
      rewrite t. exact sq. }
  assert (boundCubes : length (filter (fun j => negb (two j)) late) <= k*n).
  { apply (countImages _
             (fun e => exists p, n <= p /\ PowEnd a e 3 p /\ e-3*p < k)
             (fun j => exists p, n <= p /\ PowEnd a (k+j) 3 p /\ k+j-3*p < k)
             (fun t j => t = k+j)).
    - apply (CubeProof.countCubes a n H).
      + exact (twoInEveryWindow a n hn H free).
      + intros b c len. exact (blocksAgree a n b c len hn H free).
      + exact hn.
    - intros. lia.
    - intros j [p hp]. exists (k+j). split; [now exists p|reflexivity].
    - apply NoDup_filter, NoDup_filter, nd.
    - apply Forall_forall. intros j hj. apply filter_In in hj.
      destruct hj as [mem t]. apply Bool.negb_true_iff, Nat.eqb_neq in t.
      destruct (facts j mem) as [h cross].
      pose proof (ge_two a n hn H free (k+j) ltac:(lia)) as ge.
      destruct (proj1 (H (k+j) ltac:(lia))) as [p c].
      pose proof (cross _ p eq_refl c) as start.
      destruct (le_dec 4 (a (k+j))) as [high|low].
      + pose proof (highPowerSpan a n (k+j) _ p hn H free ltac:(lia) high c). lia.
      + assert (three : a (k+j) = 3) by lia. rewrite three in c, start.
        exists p. split; [lia|]. split; [exact c|exact start]. }
  pose proof (filter_length early xs) as split1. fold late in split1.
  pose proof (filter_length two late) as split2.
  assert (size : 3*k + (k-1)*(2*k) + k*n = (2*k+n+1)*k).
  { destruct k as [|m]; [lia|]. replace (S m - 1) with m by lia. ring. }
  lia.
Qed.

Print Assumptions countReachBacks.
