import Base

/-! Every window of seed length contains a 2, and late high powers are short. -/

namespace Curling

private theorem outputPower {a : Nat → Nat} {n e k : Nat}
    (H : IsCurl a n) (act : n ≤ e) (hk : k ≤ a e) : ∃ p, PowEnd a e k p := by
  obtain ⟨p, hp⟩ := (H e act).1
  exact ⟨p, lowerPower hp hk⟩

/-- Every letter at or beyond the seed has an equal predecessor at distance at most
the seed length. Only the availability of a square after each such letter is used. -/
theorem previousWithin {a : Nat → Nat} {n : Nat}
    (squares : ∀ j, n ≤ j → ∃ p, PowEnd a (j+1) 2 p) :
    ∀ j, n ≤ j → ∃ i, i < j ∧ j ≤ i+n ∧ a i = a j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    obtain ⟨p, pos, fit, per⟩ := squares j hj
    have earlier : a (j-p) = a j := by
      have h := per (j-p) (by omega) (by omega)
      simpa only [Nat.sub_add_cancel (show p ≤ j by omega)] using h
    by_cases small : p ≤ n
    · exact ⟨j-p, by omega, by omega, earlier⟩
    · obtain ⟨i, lt, near, eqn⟩ := ih (j-p) (by omega) (by omega)
      have copy := per i (by omega) (by omega)
      exact ⟨i+p, by omega, by omega, copy.symm.trans (eqn.trans earlier)⟩

private theorem orbitSquares {a : Nat → Nat} {n : Nat} (hn : 1 ≤ n) (H : IsCurl a n)
    (h1 : ∀ m, n ≤ m → a m ≠ 1) (j : Nat) (hj : n ≤ j) :
    ∃ p, PowEnd a (j+1) 2 p :=
  outputPower H (by omega) (ge_two H hn (by omega) (h1 _ (by omega)))

/-- Once a property of letters is absent for a whole seed-length window it never returns. -/
theorem absentAfterWindow {a : Nat → Nat} {n b : Nat} {P : Nat → Prop}
    (squares : ∀ j, n ≤ j → ∃ p, PowEnd a (j+1) 2 p)
    (gap : ∀ i, b ≤ i → i < b+n → ¬ P (a i)) : ∀ j, b ≤ j → ¬ P (a j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj hit
    by_cases early : j < b+n
    · exact gap j hj early hit
    · obtain ⟨i, lt, near, eqn⟩ := previousWithin squares j (by omega)
      exact ih i lt (by omega) (eqn.symm ▸ hit)

private theorem boundedLetters {a : Nat → Nat} {n : Nat}
    (squares : ∀ j, n ≤ j → ∃ p, PowEnd a (j+1) 2 p) : ∃ M, ∀ i, a i ≤ M := by
  have pre (b : Nat) : ∃ M, ∀ i, i < b → a i ≤ M := by
    induction b with
    | zero => exact ⟨0, fun _ h => by omega⟩
    | succ b ih =>
      obtain ⟨M, h⟩ := ih
      refine ⟨max M (a b), fun i hi => ?_⟩
      by_cases eqn : i = b
      · subst i; exact Nat.le_max_right _ _
      · exact Nat.le_trans (h i (by omega)) (Nat.le_max_left _ _)
  obtain ⟨M, h⟩ := pre n
  refine ⟨M, fun i => ?_⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases early : i < n
    · exact h i early
    · obtain ⟨j, lt, _, eqn⟩ := previousWithin squares i (by omega)
      exact eqn ▸ ih j lt

private def LeastCube (a : Nat → Nat) (e p : Nat) : Prop :=
  PowEnd a e 3 p ∧ ∀ q, PowEnd a e 3 q → p ≤ q

private theorem leastCubeExists {a : Nat → Nat} {e : Nat}
    (h : ∃ p, PowEnd a e 3 p) : ∃ p, LeastCube a e p := by
  obtain ⟨p, hp, least⟩ := exists_min h
  exact ⟨p, hp, fun q hq => Nat.le_of_not_gt (fun lt => least q lt hq)⟩

/-- At the two-copy boundary of a shortest cube, every cubic suffix has period
at least that of the outer cube, even if it extends past the outer cube's start. -/
private theorem beforeLastCopy {a : Nat → Nat} {e p q : Nat} (h : LeastCube a e p)
    (prev : PowEnd a (e-p) 3 q) : p ≤ q := by
  by_cases le : p ≤ q
  · exact le
  · obtain ⟨⟨pos, fit, per⟩, least⟩ := h
    apply least q
    refine ⟨prev.1, by have := prev.2.1; omega, fun i lo hi => ?_⟩
    by_cases shift : e-2*p ≤ i
    · have left := per (i-p) (by omega) (by omega)
      have right := per (i-p+q) (by omega) (by omega)
      have eqn := prev.2.2 (i-p) (by omega) (by omega)
      have e1 : i-p+p = i := by omega
      have e2 : i-p+q+p = i+q := by omega
      rw [e1] at left
      rw [e2] at right
      exact left.symm.trans (eqn.trans right)
    · exact prev.2.2 i (by omega) (by omega)

/-- If all sufficiently late prefixes end in cubes, their shortest cube periods
are bounded by the starting index of that coverage. -/
private theorem coveredPeriodBound {a : Nat → Nat} {B : Nat}
    (cover : ∀ e, B ≤ e → ∃ p, PowEnd a e 3 p) :
    ∀ e p, LeastCube a e p → p ≤ B := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro p h
    have pos := h.1.1
    have fit := h.1.2.1
    by_cases late : B ≤ e-p
    · obtain ⟨q, hq⟩ := leastCubeExists (cover (e-p) late)
      exact Nat.le_trans (beforeLastCopy h hq.1) (ih (e-p) (by omega) q hq)
    · omega

/-- Consecutive equal least periods one copy apart extend the same power. -/
private theorem stacked {a : Nat → Nat} {A p : Nat}
    (bound : ∀ e, A ≤ e → ∃ q, q ≤ p ∧ LeastCube a e q) :
    ∀ k e, A+k*p ≤ e → LeastCube a e p → PowEnd a e (k+3) p := by
  intro k
  induction k with
  | zero => intro e _ h; exact h.1
  | succ k ih =>
    intro e late h
    rw [Nat.succ_mul] at late
    obtain ⟨q, le, hq⟩ := bound (e-p) (by omega)
    have eqn := Nat.le_antisymm le (beforeLastCopy h hq.1)
    subst q
    obtain ⟨pos, fit, per⟩ := ih (e-p) (by omega) hq
    have cube := h.1
    change PowEnd a e ((k+3)+1) p
    refine ⟨pos, ?_, fun i lo hi => ?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [Nat.succ_mul] at lo
      by_cases earlier : i+p < e-p
      · exact per i (by omega) earlier
      · exact cube.2.2 i (by omega) hi

/-- A word of bounded suffix exponents cannot have a cube at every sufficiently
late prefix. The alphabet and the rule outside that suffix are unrestricted. -/
theorem arbitrarilyLateCubeless {a : Nat → Nat} {n M : Nat}
    (cap : ∀ e k p, n ≤ e → PowEnd a e k p → k ≤ M) (B : Nat) :
    ∃ e, B ≤ e ∧ ∀ p, ¬ PowEnd a e 3 p := by
  apply Classical.byContradiction
  intro bad
  have cover (e : Nat) (late : B ≤ e) : ∃ p, PowEnd a e 3 p := by
    apply Classical.byContradiction
    exact fun none => bad ⟨e, late, fun p hp => none ⟨p, hp⟩⟩
  have drop (K : Nat) : ∀ A, (∀ e, A ≤ e → ∃ p, p ≤ K ∧ LeastCube a e p) → False := by
    induction K with
    | zero =>
      intro A h
      obtain ⟨p, le, hp⟩ := h A (by omega)
      have := hp.1.1
      omega
    | succ K ih =>
      intro A h
      apply ih (max A n + M*(K+1))
      intro e he
      obtain ⟨p, le, hp⟩ := h e (by omega)
      by_cases eqn : p = K+1
      · subst p
        have power := stacked h M e (by omega) hp
        have := cap e (M+3) (K+1) (by omega) power
        omega
      · exact ⟨p, by omega, hp⟩
  apply drop B B
  intro e he
  obtain ⟨p, hp⟩ := leastCubeExists (cover e he)
  exact ⟨p, coveredPeriodBound cover e p hp, hp⟩

/-- Every seed-length window, including the seed itself, contains a 2 in a
hypothetical orbit that never appends 1. -/
theorem twoInEveryWindow {a : Nat → Nat} {n : Nat} (hn : 1 ≤ n) (H : IsCurl a n)
    (h1 : ∀ m, n ≤ m → a m ≠ 1) (b : Nat) : ∃ j, b ≤ j ∧ j < b+n ∧ a j = 2 := by
  have squares := orbitSquares hn H h1
  obtain ⟨M, hM⟩ := boundedLetters squares
  obtain ⟨e, late, noCube⟩ := arbitrarilyLateCubeless
    (fun e k p he hp => Nat.le_trans ((H e he).2 k p hp) (hM e)) (max b n)
  have lo := ge_two H hn (by omega : n ≤ e) (h1 e (by omega))
  have two : a e = 2 := by
    by_cases high : 3 ≤ a e
    · obtain ⟨p, hp⟩ := outputPower H (by omega) high
      exact (noCube p hp).elim
    · omega
  apply Classical.byContradiction
  intro missing
  exact absentAfterWindow (P := fun x => x = 2) squares
    (fun i h j eqn => missing ⟨i, h, j, eqn⟩) e (by omega) two

/-- In a (k+1)-st power, its last copy follows k complete copies, in every
phase. Periodicity carries the resulting lower bound back to every letter. -/
theorem lettersOfPower {a : Nat → Nat} {n e k p : Nat} (H : IsCurl a n)
    (power : PowEnd a e (k+1) p) (act : n ≤ e-p) :
    ∀ i, e-(k+1)*p ≤ i → i < e → k ≤ a i := by
  obtain ⟨pos, fit, per⟩ := power
  rw [Nat.succ_mul] at fit per ⊢
  have lift (d : Nat) : ∀ i, i+d = e → e-(k*p+p) ≤ i → i < e → k ≤ a i := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i dist lo hi
      by_cases last : e-p ≤ i
      · exact (H i (by omega)).2 k p ⟨pos, by omega, fun j hj hjp => per j (by omega) (by omega)⟩
      · rw [per i lo (by omega)]
        exact ih (d-p) (by omega) (i+p) (by omega) (by omega) (by omega)
  exact fun i h lt => lift (e-i) i (by omega) h lt

/-- Every suffix power of exponent at least four at a late prefix fits in
strictly fewer letters than the original seed length. -/
theorem highPowerSpan {a : Nat → Nat} {n e k p : Nat} (hn : 1 ≤ n) (H : IsCurl a n)
    (h1 : ∀ m, n ≤ m → a m ≠ 1) (late : 2*n ≤ e) (hk : 4 ≤ k)
    (power : PowEnd a e k p) : k*p < n := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change (l+1)*p < n
  have fit : (l+1)*p ≤ e := power.2.1
  have twice := Nat.mul_le_mul_right p (show 2 ≤ l+1 by omega)
  have high := lettersOfPower H power (by omega)
  obtain ⟨j, lo, hi, two⟩ := twoInEveryWindow hn H h1 (e-(l+1)*p)
  by_cases long : n ≤ (l+1)*p
  · have greater := high j lo (by omega)
    omega
  · omega

end Curling
