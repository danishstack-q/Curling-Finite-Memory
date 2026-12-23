From Curling Require Import Base.

(** Seed-length windows in a 1-free curling orbit. *)

Local Lemma outputPower (a : Word) (n e k : nat) :
  IsCurl a n -> n <= e -> k <= a e -> exists p, PowEnd a e k p.
Proof.
  intros H he hk. destruct (proj1 (H e he)) as [p hp].
  exists p. exact (lowerPower a e (a e) k p hp hk).
Qed.

(** A square after each letter gives an equal predecessor at distance at most n. *)
Theorem previousWithin (a : Word) (n : nat) :
  (forall j, n <= j -> exists p, PowEnd a (j+1) 2 p) ->
  forall j, n <= j -> exists i, i < j /\ j <= i+n /\ a i = a j.
Proof.
  intros squares j. induction j as [j ih] using lt_wf_ind.
  intro hj. destruct (squares j hj) as [p [pos [fit per]]].
  assert (earlier : a (j-p) = a j).
  { pose proof (per (j-p) ltac:(lia) ltac:(lia)) as eqn.
    rewrite Nat.sub_add in eqn by lia. exact eqn. }
  destruct (le_dec p n) as [small|large].
  - exists (j-p). repeat split; lia.
  - destruct (ih (j-p) ltac:(lia) ltac:(lia)) as [i [lt [near eqn]]].
    exists (i+p). split; [lia|]. split; [lia|].
    rewrite <- (per i ltac:(lia) ltac:(lia)), eqn. exact earlier.
Qed.

Local Lemma orbitSquares (a : Word) (n : nat) :
  1 <= n -> IsCurl a n -> Free a n ->
  forall j, n <= j -> exists p, PowEnd a (j+1) 2 p.
Proof.
  intros hn H free j hj. apply (squareAt a n hn H free). lia.
Qed.

(** Trace any later letter back into the window, retaining a witness. *)
Local Lemma inWindow (a : Word) (n b : nat) :
  (forall j, n <= j -> exists p, PowEnd a (j+1) 2 p) ->
  forall j, b <= j -> exists i, b <= i /\ i < b+n /\ a i = a j.
Proof.
  intros squares j. induction j as [j ih] using lt_wf_ind. intro hj.
  destruct (lt_dec j (b+n)) as [early|late].
  - exists j. repeat split; lia.
  - destruct (previousWithin a n squares j ltac:(lia)) as [i [lt [near eqn]]].
    rewrite <- eqn. apply ih; lia.
Qed.

Theorem absentAfterWindow (a : Word) (n b : nat) (P : nat -> Prop) :
  (forall j, n <= j -> exists p, PowEnd a (j+1) 2 p) ->
  (forall i, b <= i -> i < b+n -> ~ P (a i)) ->
  forall j, b <= j -> ~ P (a j).
Proof.
  intros squares gap j hj.
  destruct (inWindow a n b squares j hj) as [i [lo [hi eqn]]].
  rewrite <- eqn. exact (gap i lo hi).
Qed.

Local Lemma boundedLetters (a : Word) (n : nat) :
  (forall j, n <= j -> exists p, PowEnd a (j+1) 2 p) ->
  exists M, forall i, a i <= M.
Proof.
  intro squares.
  assert (pre : forall b, exists M, forall i, i < b -> a i <= M).
  { intro b. induction b as [|b [M hM]].
    - exists 0. intros i hi. lia.
    - exists (Nat.max M (a b)). intros i hi.
      destruct (Nat.eq_dec i b) as [->|ne].
      + apply Nat.le_max_r.
      + specialize (hM i ltac:(lia)). lia. }
  destruct (pre n) as [M hM]. exists M. intro j.
  destruct (inWindow a n 0 squares j (Nat.le_0_l j)) as [i [_ [hi eqn]]].
  rewrite <- eqn. exact (hM i hi).
Qed.

(** Finite search gives both minimality and an explicit failure case. *)
Local Lemma firstBelow (P : nat -> Prop) (dec : forall i, P i \/ ~ P i) :
  forall t, (exists i, i < t /\ P i /\ forall j, P j -> i <= j) \/
            (forall i, i < t -> ~ P i).
Proof.
  intro t. induction t as [|t [[i [lt h]]|none]].
  - right. intros i hi. lia.
  - left. exists i. split; [lia|exact h].
  - destruct (dec t) as [yes|no].
    + left. exists t. split; [lia|]. split; [exact yes|].
      intros j hj. destruct (le_dec t j) as [le|lt]; [exact le|].
      exfalso. exact (none j ltac:(lia) hj).
    + right. intros i hi. destruct (Nat.eq_dec i t) as [->|ne].
      * exact no.
      * apply none. lia.
Qed.

Local Definition LeastCube (a : Word) (e p : nat) : Prop :=
  PowEnd a e 3 p /\ forall q, PowEnd a e 3 q -> p <= q.

Local Lemma cubeDec (a : Word) (e p : nat) :
  PowEnd a e 3 p \/ ~ PowEnd a e 3 p.
Proof.
  destruct (le_dec 1 p) as [pos|neg]; [|right; intros [h _]; lia].
  destruct (le_dec (3*p) e) as [fit|long]; [|right; intros [_ [h _]]; lia].
  set (bad := fun i => e-3*p <= i /\ i+p < e /\ a i <> a (i+p)).
  assert (dec : forall i, bad i \/ ~ bad i) by (unfold bad; intros; lia).
  destruct (firstBelow bad dec e) as [[i [_ [[lo [hi ne]] _]]]|none].
  - right. intros [_ [_ per]]. exact (ne (per i lo hi)).
  - left. split; [exact pos|]. split; [exact fit|]. intros i lo hi.
    specialize (none i ltac:(lia)). unfold bad in none. lia.
Qed.

Local Lemma cubeOrNone (a : Word) (e : nat) :
  (exists p, LeastCube a e p) \/ (forall p, ~ PowEnd a e 3 p).
Proof.
  destruct (firstBelow (PowEnd a e 3) (cubeDec a e) (S e))
    as [[p [_ h]]|none].
  - left. exists p. exact h.
  - right. intros p hp. apply (none p); [|exact hp].
    destruct hp as [_ [fit _]]. lia.
Qed.

Local Lemma leastCubeExists (a : Word) (e : nat) :
  (exists p, PowEnd a e 3 p) -> exists p, LeastCube a e p.
Proof.
  intros [p hp]. destruct (cubeOrNone a e) as [least|none].
  - exact least.
  - exfalso. exact (none p hp).
Qed.

(** A cube ending one period before a shortest cube has no smaller period. *)
Local Lemma beforeLastCopy (a : Word) (e p q : nat) :
  LeastCube a e p -> PowEnd a (e-p) 3 q -> p <= q.
Proof.
  intros [[pos [fit per]] least] prev.
  destruct (le_dec p q) as [le|gt]; [exact le|].
  apply least. destruct prev as [qpos [qfit qper]].
  split; [exact qpos|]. split; [lia|]. intros i lo hi.
  destruct (le_dec (e-2*p) i) as [shift|early].
  - pose proof (per (i-p) ltac:(lia) ltac:(lia)) as l.
    pose proof (per (i-p+q) ltac:(lia) ltac:(lia)) as r.
    replace (i-p+p) with i in l by lia.
    replace (i-p+q+p) with (i+q) in r by lia.
    rewrite <- l, <- r. apply qper; lia.
  - apply qper; lia.
Qed.

(** If every late prefix ends in a cube, the shortest periods are bounded. *)
Local Lemma coveredPeriodBound (a : Word) (B : nat) :
  (forall e, B <= e -> exists p, PowEnd a e 3 p) ->
  forall e p, LeastCube a e p -> p <= B.
Proof.
  intros cover e. induction e as [e ih] using lt_wf_ind. intros p h.
  pose proof (proj1 (proj1 h)) as pos.
  pose proof (proj1 (proj2 (proj1 h))) as fit.
  destruct (le_dec B (e-p)) as [late|early]; [|lia].
  destruct (leastCubeExists a (e-p) (cover _ late)) as [q hq].
  pose proof (beforeLastCopy a e p q h (proj1 hq)).
  pose proof (ih (e-p) ltac:(lia) q hq). lia.
Qed.

(** Equal shortest periods one copy apart stack into a higher power. *)
Local Lemma stacked (a : Word) (A p : nat) :
  (forall e, A <= e -> exists q, q <= p /\ LeastCube a e q) ->
  forall k e, A+k*p <= e -> LeastCube a e p -> PowEnd a e (k+3) p.
Proof.
  intros bound k. induction k as [|k IH]; intros e late h; [exact (proj1 h)|].
  rewrite Nat.mul_succ_l in late.
  destruct (bound (e-p) ltac:(lia)) as [q [le hq]].
  pose proof (beforeLastCopy a e p q h (proj1 hq)).
  assert (q = p) by lia. subst q.
  destruct (IH (e-p) ltac:(lia) hq) as [pos [fit per]].
  destruct h as [[_ [cfit cube]] _].
  split; [exact pos|]. split; [simpl; lia|].
  intros i lo hi. simpl in lo.
  destruct (lt_dec (i+p) (e-p)) as [earlier|later].
  - apply per; simpl in *; lia.
  - apply cube; lia.
Qed.

(** With bounded exponents, not every late prefix can end in a cube. *)
Local Lemma notAlwaysCube (a : Word) (n M B : nat) :
  (forall e k p, n <= e -> PowEnd a e k p -> k <= M) ->
  (forall e, B <= e -> exists p, PowEnd a e 3 p) -> False.
Proof.
  intros cap cover.
  assert (drop : forall K A,
             (forall e, A <= e -> exists p, p <= K /\ LeastCube a e p) -> False).
  { induction K as [|K IH]; intros A h.
    - destruct (h A (le_n A)) as [p [le [[pos _] _]]]. lia.
    - apply (IH (Nat.max A n + M*(K+1))). intros e he.
      destruct (h e ltac:(lia)) as [p [le hp]].
      destruct (Nat.eq_dec p (S K)) as [->|ne].
      + assert (power : PowEnd a e (M+3) (S K)).
        { apply (stacked a A (S K) h M e); [nia|exact hp]. }
        pose proof (cap e _ _ ltac:(lia) power). lia.
      + exists p. split; [lia|exact hp]. }
  apply (drop B B). intros e he.
  destruct (leastCubeExists a e (cover e he)) as [p hp].
  exists p. split; [|exact hp]. exact (coveredPeriodBound a B cover e p hp).
Qed.

(** Every window of [n] letters, the seed included, contains a 2. *)
Theorem twoInEveryWindow (a : Word) (n : nat) :
  1 <= n -> IsCurl a n -> Free a n ->
  forall b, exists j, b <= j /\ j < b+n /\ a j = 2.
Proof.
  intros hn H free b.
  pose proof (orbitSquares a n hn H free) as squares.
  destruct (boundedLetters a n squares) as [M hM].
  assert (dec : forall i, (b <= i /\ a i = 2) \/ ~ (b <= i /\ a i = 2))
    by (intro; lia).
  destruct (firstBelow _ dec (b+n)) as [[j [hi [[lo two] _]]]|none].
  { exists j. repeat split; assumption. }
  exfalso. apply (notAlwaysCube a n M (Nat.max b n)).
  - intros e k p he hp. pose proof (proj2 (H e he) k p hp).
    specialize (hM e). lia.
  - intros e late.
    destruct (cubeOrNone a e) as [[p [c _]]|nocube]; [now exists p|exfalso].
    pose proof (ge_two a n hn H free e ltac:(lia)) as lo.
    destruct (le_dec 3 (a e)) as [high|low].
    + destruct (outputPower a n e 3 H ltac:(lia) high) as [p hp].
      exact (nocube p hp).
    + apply (absentAfterWindow a n b (fun x => x = 2) squares
               (fun i l h two => none i h (conj l two)) e); lia.
Qed.

(** In a [(k+1)]-st power every letter is at least [k]. *)
Theorem lettersOfPower (a : Word) (n e k p : nat) :
  IsCurl a n -> PowEnd a e (S k) p -> n <= e-p ->
  forall i, e - S k * p <= i -> i < e -> k <= a i.
Proof.
  intros H [pos [fit per]] act. simpl in *.
  assert (lift : forall d i, i+d = e -> e-(p+k*p) <= i -> i < e -> k <= a i).
  { induction d as [d IH] using lt_wf_ind. intros i dist lo hi.
    destruct (le_dec (e-p) i) as [last|early].
    - apply (proj2 (H i ltac:(lia)) k p).
      split; [exact pos|]. split; [lia|]. intros j hj hjp. apply per; lia.
    - rewrite (per i lo ltac:(lia)). apply (IH (d-p)); lia. }
  intros i lo hi. apply (lift (e-i)); lia.
Qed.

(** A late power of exponent at least 4 is shorter than the seed. *)
Theorem highPowerSpan (a : Word) (n e k p : nat) :
  1 <= n -> IsCurl a n -> Free a n -> 2*n <= e -> 4 <= k ->
  PowEnd a e k p -> k*p < n.
Proof.
  intros hn H free late hk power. destruct k as [|l]; [lia|].
  pose proof (proj1 (proj2 power)) as fit.
  assert (2*p <= S l * p) by (apply Nat.mul_le_mono_r; lia).
  pose proof (lettersOfPower a n e l p H power ltac:(lia)) as high.
  destruct (twoInEveryWindow a n hn H free (e - S l * p)) as [j [lo [hi two]]].
  destruct (le_dec n (S l * p)) as [long|short]; [|lia].
  specialize (high j lo ltac:(lia)). lia.
Qed.
