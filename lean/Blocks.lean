import Windows

/-! After a late 2, the letters up to the next 2 are determined by the block itself:
a power of exponent at least 4 cannot reach back past the 2. -/

namespace Curling

variable {a : Nat → Nat} {n b c i k p len : Nat}

private theorem transfer (H : IsCurl a n) (lb : 2*n ≤ b) (two : a b = 2)
    (same : ∀ j, j < i → a (b+1+j) = a (c+1+j)) (hk : 4 ≤ k)
    (pow : PowEnd a (b+1+i) k p) : PowEnd a (c+1+i) k p := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  obtain ⟨pos, fit, per⟩ := pow
  have twice := Nat.mul_le_mul_right p (show 2 ≤ l+1 by omega)
  have start : b < b+1+i-(l+1)*p := by
    by_cases before : b+1+i-(l+1)*p ≤ b
    · have := lettersOfPower H ⟨pos, fit, per⟩ (by omega) b before (by omega)
      omega
    · omega
  refine ⟨pos, by omega, fun j lo hi => ?_⟩
  have h := per (b+1+(j-(c+1))) (by omega) (by omega)
  rw [same _ (by omega), show b+1+(j-(c+1))+p = b+1+(j-(c+1)+p) by omega,
    same _ (by omega), show c+1+(j-(c+1)) = j by omega,
    show c+1+(j-(c+1)+p) = j+p by omega] at h
  exact h

/-- All late 2-free blocks are prefixes of one word. -/
theorem blocksAgree (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ m, n ≤ m → a m ≠ 1)
    (lb : 2*n ≤ b) (lc : 2*n ≤ c) (tb : a b = 2) (tc : a c = 2)
    (fb : ∀ i, i < len → a (b+1+i) ≠ 2) (fc : ∀ i, i < len → a (c+1+i) ≠ 2) :
    ∀ i, i < len → a (b+1+i) = a (c+1+i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have same : ∀ j, j < i → a (b+1+j) = a (c+1+j) := fun j hj => ih j hj (by omega)
    have gb := ge_two H hn (by omega : n ≤ b+1+i) (h1 _ (by omega))
    have gc := ge_two H hn (by omega : n ≤ c+1+i) (h1 _ (by omega))
    have nb := fb i hi
    have nc := fc i hi
    obtain ⟨p, hp⟩ := (H (b+1+i) (by omega)).1
    obtain ⟨q, hq⟩ := (H (c+1+i) (by omega)).1
    have up : 4 ≤ a (b+1+i) → a (b+1+i) ≤ a (c+1+i) := fun big =>
      (H (c+1+i) (by omega)).2 _ p (transfer H lb tb same big hp)
    have down : 4 ≤ a (c+1+i) → a (c+1+i) ≤ a (b+1+i) := fun big =>
      (H (b+1+i) (by omega)).2 _ q
        (transfer H lc tc (fun j hj => (same j hj).symm) big hq)
    omega

end Curling
