From Curling Require Import Base Windows.

(** After a late 2, the letters up to the next 2 are determined by the block
    itself: a power of exponent at least 4 cannot reach back past the 2. *)

Local Lemma transfer (a : Word) (n b c i k p : nat) :
  IsCurl a n -> 2*n <= b -> 2*n <= c -> a b = 2 ->
  (forall j, j < i -> a (b+1+j) = a (c+1+j)) ->
  4 <= k -> PowEnd a (b+1+i) k p -> PowEnd a (c+1+i) k p.
Proof.
  intros H lb lc two same hk [pos [fit per]].
  destruct k as [|l]; [lia|].
  assert (2*p <= S l * p) by (apply Nat.mul_le_mono_r; lia).
  assert (start : b < b+1+i - S l * p).
  { destruct (le_dec (b+1+i - S l * p) b) as [before|after]; [|lia].
    pose proof (lettersOfPower a n (b+1+i) l p H
                  (conj pos (conj fit per)) ltac:(lia) b before ltac:(lia)). lia. }
  split; [exact pos|]. split; [lia|]. intros j lo hi.
  replace j with (c+1+(j-c-1)) by lia.
  replace (c+1+(j-c-1)+p) with (c+1+(j-c-1+p)) by lia.
  rewrite <- (same (j-c-1)) by lia. rewrite <- (same (j-c-1+p)) by lia.
  replace (b+1+(j-c-1+p)) with (b+1+(j-c-1)+p) by lia.
  apply per; lia.
Qed.

Theorem blocksAgree (a : Word) (n b c len : nat) :
  1 <= n -> IsCurl a n -> Free a n -> 2*n <= b -> 2*n <= c ->
  a b = 2 -> a c = 2 ->
  (forall i, i < len -> a (b+1+i) <> 2) ->
  (forall i, i < len -> a (c+1+i) <> 2) ->
  forall i, i < len -> a (b+1+i) = a (c+1+i).
Proof.
  intros hn H free lb lc tb tc fb fc i. induction i as [i IH] using lt_wf_ind.
  intro hi.
  assert (same : forall j, j < i -> a (b+1+j) = a (c+1+j))
    by (intros j hj; apply IH; lia).
  pose proof (ge_two a n hn H free (b+1+i) ltac:(lia)) as gb.
  pose proof (ge_two a n hn H free (c+1+i) ltac:(lia)) as gc.
  specialize (fb i hi). specialize (fc i hi).
  destruct (proj1 (H (b+1+i) ltac:(lia))) as [p hp].
  destruct (proj1 (H (c+1+i) ltac:(lia))) as [q hq].
  assert (4 <= a (b+1+i) -> a (b+1+i) <= a (c+1+i)).
  { intro big. apply (proj2 (H (c+1+i) ltac:(lia)) _ p).
    exact (transfer a n b c i _ p H lb lc tb same big hp). }
  assert (4 <= a (c+1+i) -> a (c+1+i) <= a (b+1+i)).
  { intro big. apply (proj2 (H (b+1+i) ltac:(lia)) _ q).
    refine (transfer a n c b i _ q H lc lb tc _ big hq).
    intros j hj. symmetry. exact (same j hj). }
  lia.
Qed.
