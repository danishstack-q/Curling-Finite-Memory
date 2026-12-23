/-! Definitions. Positions start at 0 and the end of a power is exclusive. -/

namespace Curling

/-- The prefix `a[0..e)` ends with a `k`-th power of period `p`. -/
def PowEnd (a : Nat → Nat) (e k p : Nat) : Prop :=
  1 ≤ p ∧ k * p ≤ e ∧ ∀ i, e - k * p ≤ i → i + p < e → a i = a (i + p)

/-- From position `n` on, each letter is the curling number of the prefix before it:
the largest `k` such that the prefix ends with a `k`-th power. -/
def IsCurl (a : Nat → Nat) (n : Nat) : Prop :=
  ∀ m, n ≤ m → (∃ p, PowEnd a m (a m) p) ∧ ∀ k p, PowEnd a m k p → k ≤ a m

/-- After cutting at `k`, step `j` cannot be computed from the letters since the cut:
no power of the required exponent `a (k+j)` fits inside them. -/
def ReachBack (a : Nat → Nat) (k j : Nat) : Prop :=
  ¬ ∃ p, PowEnd a (k+j) (a (k+j)) p ∧ a (k+j) * p ≤ j

theorem ge_two {a : Nat → Nat} {n m : Nat} (H : IsCurl a n) (hn : 1 ≤ n) (hm : n ≤ m)
    (h1 : a m ≠ 1) : 2 ≤ a m := by
  have := (H m hm).2 1 1 ⟨Nat.le_refl 1, by omega, fun i h1 h2 => by omega⟩
  omega

theorem lowerPower {a : Nat → Nat} {e k l p : Nat}
    (h : PowEnd a e k p) (hl : l ≤ k) : PowEnd a e l p := by
  have le := Nat.mul_le_mul_right p hl
  exact ⟨h.1, Nat.le_trans le h.2.1, fun i lo hi => h.2.2 i (by omega) hi⟩

theorem exists_min {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hm : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hpm⟩ := hm
      exact ih m hmn hpm
    · exact ⟨n, hn, fun m hmn hpm => hm ⟨m, hmn, hpm⟩⟩

end Curling
