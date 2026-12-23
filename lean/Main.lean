import Blocks

/-! For a 1-free curling orbit with seed length `n` and any cut `k ≥ n`, at most
`(2k+n+1)k` later letters depend on the letters before the cut. -/

namespace Curling

variable {a : Nat → Nat} {n s p q e f d : Nat}

/-- The last 2 before e lies d letters back, in the region of the block rule. -/
structure LastTwo (a : Nat → Nat) (n e d : Nat) : Prop where
  pos : 1 ≤ d
  near : d ≤ n
  late : 2*n ≤ e-d
  two : a (e-d) = 2
  free : ∀ i, i < d-1 → a (e-d+1+i) ≠ 2

theorem lastTwoExists (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1)
    (late : 3*n ≤ e) : ∃ d, LastTwo a n e d := by
  obtain ⟨j, lo, hi, two⟩ := twoInEveryWindow hn H h1 (e-n)
  obtain ⟨d, ⟨pos, eq⟩, first⟩ := exists_min
    (P := fun k => 1 ≤ k ∧ a (e-k) = 2)
    ⟨e-j, by omega, by rwa [show e-(e-j) = j by omega]⟩
  have near : d ≤ e-j := Nat.le_of_not_gt fun lt =>
    first (e-j) lt ⟨by omega, by rwa [show e-(e-j) = j by omega]⟩
  refine ⟨d, pos, by omega, by omega, eq, ?_⟩
  intro i small hit
  exact first (d-1-i) (by omega) ⟨by omega, by
    rwa [show e-(d-1-i) = e-d+1+i by omega]⟩

/-- Equal distances give identical suffixes from the last 2 onwards. -/
theorem LastTwo.agree (left : LastTwo a n e d) (right : LastTwo a n f d)
    (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1) :
    ∀ i, i < d → a (e-d+i) = a (f-d+i) := by
  intro i hi
  cases i with
  | zero => exact left.two.trans right.two.symm
  | succ i =>
    have h := blocksAgree hn H h1 left.late right.late left.two right.two
      left.free right.free i (by omega)
    simpa only [show e-d+1+i = e-d+(i+1) by omega, show f-d+1+i = f-d+(i+1) by omega] using h

private theorem rootSuffix (c : PowEnd a (s+3*p) 3 p) (fits : d ≤ p)
    {i : Nat} (hi : i < d) : a (s+p-d+i) = a (s+3*p-d+i) := by
  have h := c.2.2 (s+p-d+i) (by omega) (by omega)
  have k := c.2.2 (s+p-d+i+p) (by omega) (by omega)
  rw [show s+p-d+i+p+p = s+3*p-d+i by omega] at k
  exact h.trans k

/-- Short spacing would give period q-p through the smaller cube.
A 2 in its last copy could not follow the resulting cube. -/
theorem cubeSpacing (H : IsCurl a n) (c : PowEnd a (s+3*p) 3 p)
    (c' : PowEnd a (s+3*q) 3 q) (lt : p < q)
    (last : LastTwo a n (s+3*p) d) (fits : d ≤ p) : 3*p ≤ 2*q := by
  apply Nat.le_of_not_gt
  intro overlap
  have atTwo : PowEnd a (s+3*p-d) 3 (q-p) := by
    refine ⟨by omega, by omega, ?_⟩
    intro i lo hi
    by_cases early : i < s+p
    · have l := c'.2.2 i (by omega) (by omega)
      have r := c.2.2 (i+(q-p)) (by omega) (by omega)
      rw [show i+(q-p)+p = i+q by omega] at r
      exact l.trans r.symm
    · have l := c.2.2 (i-p) (by omega) (by omega)
      have r := c'.2.2 (i-p) (by omega) (by omega)
      rw [show i-p+p = i by omega] at l
      rw [show i-p+q = i+(q-p) by omega] at r
      exact l.symm.trans r
  have := (H _ (Nat.le_trans (by omega) last.late)).2 _ _ atTwo
  rw [last.two] at this
  omega

/-- Two cubes sharing their start cannot have matching last-2 distances
when both terminal blocks begin in the last copy and obey the block rule. -/
theorem differentDistances (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1)
    (c : PowEnd a (s+3*p) 3 p) (c' : PowEnd a (s+3*q) 3 q) (lt : p < q)
    (last : LastTwo a n (s+3*p) d) (last' : LastTwo a n (s+3*q) d)
    (fits : d ≤ p) : False := by
  have gap := cubeSpacing H c c' lt last fits
  have pos := last.pos
  have late := last.late
  have two : a (s+q+3*p-d) = 2 := by
    have h := c'.2.2 (s+3*p-d) (by omega) (by omega)
    rw [show s+3*p-d+q = s+q+3*p-d by omega] at h
    exact h.symm.trans last.two
  have shifted : PowEnd a (s+q+3*p-d) 3 p := by
    refine ⟨c.1, by omega, ?_⟩
    intro i lo hi
    have r := c'.2.2 (i+p-q) (by omega) (by omega)
    rw [show i+p-q+q = i+p by omega] at r
    refine Eq.trans ?_ r
    by_cases before : i < s+q
    · let j := i-(s+q-d)
      have hj : j < d := by dsimp [j]; omega
      have agree := last.agree last' hn H h1 j hj
      have eq := (rootSuffix c' (by omega : d ≤ q) hj).trans
        (agree.symm.trans (rootSuffix c fits hj).symm)
      rw [show s+q-d+j = i by dsimp [j]; omega,
          show s+p-d+j = i+p-q by dsimp [j]; omega] at eq
      exact eq
    · have l := c'.2.2 (i-q) (by omega) (by omega)
      rw [show i-q+q = i by omega] at l
      have cmp := c.2.2 (i-q) (by omega) (by omega)
      rw [show i-q+p = i+p-q by omega] at cmp
      exact l.symm.trans cmp
  have := (H (s+q+3*p-d) (by omega)).2 3 p shifted
  omega

/-! ### Counting by finite lists of possible endpoints -/

/-- All members of P occur among the first k values of a list indexed by ℕ.
The list may include repetitions and nonmembers. -/
def AtMost (k : Nat) (P : Nat → Prop) : Prop :=
  ∃ list : Nat → Nat, ∀ x, P x → ∃ i, i < k ∧ list i = x

variable {P R : Nat → Prop} {k l m : Nat}

theorem AtMost.subset (h : AtMost k P) (inc : ∀ x, R x → P x) : AtMost k R := by
  obtain ⟨list, cover⟩ := h
  exact ⟨list, fun x hx => cover x (inc x hx)⟩

theorem AtMost.union (h : AtMost k P) (g : AtMost l R) :
    AtMost (k+l) (fun x => P x ∨ R x) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := g
  refine ⟨fun i => if i < k then f i else g (i-k), ?_⟩
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i, hi, eq⟩ := hf x hx
    exact ⟨i, by omega, by simp only [ite_eq_left hi, eq]⟩
  · obtain ⟨i, hi, eq⟩ := hg x hx
    exact ⟨k+i, by omega, by simp only [ite_eq_right (by omega : ¬k+i < k), Nat.add_sub_cancel_left, eq]⟩

private theorem interval (b k : Nat) : AtMost k (fun x => b ≤ x ∧ x < b+k) :=
  ⟨fun i => b+i, fun x hx => ⟨x-b, by omega, Nat.add_sub_of_le hx.1⟩⟩

/-- To enumerate images, it is enough that each source has at most one image.
The relation need not be defined on unused list entries. -/
theorem AtMost.image (h : AtMost k P) (rel : Nat → Nat → Prop)
    (unique : ∀ x y z, rel x y → rel x z → y = z)
    (source : ∀ y, R y → ∃ x, P x ∧ rel x y) : AtMost k R := by
  classical
  obtain ⟨list, cover⟩ := h
  let next := fun x => if h : ∃ y, rel x y then Classical.choose h else 0
  refine ⟨fun i => next (list i), ?_⟩
  intro y hy
  obtain ⟨x, hx, edge⟩ := source y hy
  obtain ⟨i, hi, eq⟩ := cover x hx
  refine ⟨i, hi, ?_⟩
  have ex : ∃ z, rel x z := ⟨y, edge⟩
  simp only [eq, next, dite_eq_left ex]
  exact unique x _ y (Classical.choose_spec ex) edge

theorem AtMost.eventually (h : AtMost k P) : ∃ B, ∀ x, B < x → ¬ P x := by
  obtain ⟨list, cover⟩ := h
  have bound (m : Nat) : ∃ B, ∀ i, i < m → list i ≤ B := by
    induction m with
    | zero => exact ⟨0, fun _ h => by omega⟩
    | succ m ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨max b (list m), ?_⟩
      intro i hi
      by_cases eq : i = m
      · subst i; exact Nat.le_max_right _ _
      · exact Nat.le_trans (hb i (by omega)) (Nat.le_max_left _ _)
  obtain ⟨B, hB⟩ := bound k
  refine ⟨B, fun x hx hit => ?_⟩
  obtain ⟨i, hi, eq⟩ := cover x hit
  have := hB i hi
  omega

private def CubeLabel (a : Nat → Nat) (n i e : Nat) : Prop :=
  ∃ s p d, e = s+3*p ∧ PowEnd a e 3 p ∧ LastTwo a n e d ∧ d ≤ p ∧ i = s*n+(d-1)

private theorem cubeUnique (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1) :
    ∀ i e f, CubeLabel a n i e → CubeLabel a n i f → e = f := by
  rintro i e f ⟨s,p,d,rfl,c,last,fit,rfl⟩ ⟨t,q,b,rfl,c',last',fit',eq⟩
  have ld := last.pos
  have ud := last.near
  have lb := last'.pos
  have ub := last'.near
  have same : s = t := by
    rcases Nat.lt_trichotomy s t with lt|eqn|gt
    · have le := Nat.mul_le_mul_right n lt
      rw [Nat.succ_mul] at le
      omega
    · exact eqn
    · have le := Nat.mul_le_mul_right n gt
      rw [Nat.succ_mul] at le
      omega
  subst t
  have : d = b := by omega
  subst b
  rcases Nat.lt_trichotomy p q with lt|eqn|gt
  · exact (differentDistances hn H h1 c c' lt last last' fit).elim
  · rw [eqn]
  · exact (differentDistances hn H h1 c' c gt last' last fit').elim

/-- At most k*n long cubes have a starting position before the cut k.
No shortest-period assumption is needed. -/
theorem countCubes (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1)
    (k : Nat) : AtMost (k*n) (fun e =>
      ∃ p, n ≤ p ∧ PowEnd a e 3 p ∧ e-3*p < k) := by
  apply (interval 0 (k*n)).image (CubeLabel a n) (cubeUnique hn H h1)
  rintro e ⟨p, big, c, early⟩
  have fit := c.2.1
  obtain ⟨d, last⟩ := lastTwoExists hn H h1 (by omega : 3*n ≤ e)
  have near := last.near
  have le := Nat.mul_le_mul_right n early
  rw [Nat.succ_mul] at le
  exact ⟨(e-3*p)*n+(d-1), ⟨by omega, by omega⟩, e-3*p, p, d, by omega, c,
    last, by omega, rfl⟩

/-! ### Squares alone -/

/-- Every square at e begins strictly before m. -/
def Cross (a : Nat → Nat) (m e : Nat) : Prop :=
  ∀ p, PowEnd a e 2 p → e-2*p < m

/-- If no square is local at e, no square at its midpoint is contained in
the first half. Otherwise copying it into the second half is a contradiction. -/
theorem Cross.parent (h : Cross a m e) (c : PowEnd a e 2 p) (late : m ≤ e-p) :
    Cross a (e-2*p) (e-p) := by
  intro q small
  have fit := c.2.1
  have fit' := small.2.1
  apply Nat.lt_of_not_ge
  intro inside
  have copied : PowEnd a e 2 q := by
    refine ⟨small.1, by omega, ?_⟩
    intro i lo hi
    have l := c.2.2 (i-p) (by omega) (by omega)
    have r := c.2.2 (i-p+q) (by omega) (by omega)
    have cmp := small.2.2 (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at l
    rw [show i-p+q+p = i+q by omega] at r
    exact l.symm.trans (cmp.trans r)
  have := h q copied
  omega

private theorem squareAt (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1)
    (late : n ≤ e) : ∃ p, PowEnd a e 2 p := by
  obtain ⟨p, c⟩ := (H e late).1
  exact ⟨p, lowerPower c (ge_two H hn late (h1 _ late))⟩

/-- For squares alone the end of dependence even has a time bound.
Only existence of square suffixes from n onwards is used. -/
theorem squareTime (hn : 1 ≤ n) (squares : ∀ e, n ≤ e → ∃ p, PowEnd a e 2 p)
    (m : Nat) : ∀ e, n*2^m ≤ e → ¬ Cross a m e := by
  induction m with
  | zero =>
    intro e he h
    simp only [Nat.pow_zero, Nat.mul_one] at he
    obtain ⟨p,c⟩ := squares e he
    exact Nat.not_lt_zero _ (h p c)
  | succ m ih =>
    intro e he h
    rw [Nat.pow_succ, ← Nat.mul_assoc] at he
    have positive : 0 < 2^m := Nat.pow_pos (by decide)
    have bound := Nat.le_mul_of_pos_right n positive
    obtain ⟨p,c⟩ := squares e (by omega)
    have fit := c.2.1
    have pos := c.1
    have start := h p c
    have pow := Nat.lt_two_pow_self (n := m)
    have le := Nat.le_mul_of_pos_left (2^m) hn
    exact ih (e-p) (by omega) (fun q hq => Nat.lt_of_lt_of_le
      (h.parent c (by omega) q hq) (by omega))


/-- Two comparable squares with the same midpoint give a square of period
q-p at that midpoint, entirely inside the first half of the longer square. -/
theorem midpointSquare (c : PowEnd a e 2 p) (c' : PowEnd a f 2 q)
    (mid : e-p = f-q) (lt : p < q) (near : q ≤ 2*p) :
    PowEnd a (f-q) 2 (q-p) := by
  have fit := c.2.1
  have fit' := c'.2.1
  refine ⟨by omega, by omega, ?_⟩
  intro i lo hi
  have l := c'.2.2 i (by omega) (by omega)
  have r := c.2.2 (i+(q-p)) (by omega) (by omega)
  rw [show i+(q-p)+p = i+q by omega] at r
  exact l.trans r.symm

/-- A midpoint at or beyond 2k belongs to at most one square ending where
all square suffixes cross the cut k. -/
theorem midpointUnique (c : PowEnd a e 2 p) (c' : PowEnd a f 2 q)
    (he : Cross a k e) (hf : Cross a k f) (mid : e-p = f-q) (late : 2*k ≤ e-p) :
    e = f := by
  have fit := c.2.1
  have fit' := c'.2.1
  have left := he p c
  have right := hf q c'
  rcases Nat.lt_trichotomy p q with lt|eq|gt
  · have small := midpointSquare c c' mid lt (by omega)
    have := hf.parent c' (by omega) _ small
    omega
  · omega
  · have small := midpointSquare c' c mid.symm gt (by omega)
    have := he.parent c (by omega) _ small
    omega

private theorem countChildren (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1)
    (hk : n ≤ k) (hm : m+1 ≤ k)
    (parents : AtMost l (fun e => 2*k ≤ e ∧ Cross a m e)) :
    AtMost l (fun e => 4*k ≤ e ∧ Cross a (m+1) e) := by
  apply parents.image (fun t e => 2*k ≤ t ∧ Cross a (m+1) e ∧ ∃ p, PowEnd a e 2 p ∧ e-p = t)
  · rintro t e f ⟨late,he,p,c,rfl⟩ ⟨_,hf,q,c',mid⟩
    exact midpointUnique c c' he hf mid.symm (by omega)
  · rintro e ⟨late,h⟩
    obtain ⟨p, c⟩ := squareAt hn H h1 (by omega : n ≤ e)
    have fit := c.2.1
    have start := h p c
    exact ⟨e-p, ⟨by omega, fun q hq =>
      Nat.lt_of_lt_of_le (h.parent c (by omega) q hq) (by omega)⟩,
      by omega, h, p, c, rfl⟩

/-- Each step of the midpoint recursion consumes one possible starting
position. Only the 2k endpoints in [2k,4k) need to be added at each step. -/
theorem countSquares (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1)
    (hk : n ≤ k) (m : Nat) (hm : m ≤ k) :
    AtMost (m*(2*k)) (fun e => 2*k ≤ e ∧ Cross a m e) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    rintro e ⟨late,h⟩
    obtain ⟨p,c⟩ := squareAt hn H h1 (by omega : n ≤ e)
    exact (Nat.not_lt_zero _ (h p c)).elim
  | succ m ih =>
    have big := countChildren hn H h1 hk hm (ih (by omega))
    rw [Nat.succ_mul]
    apply (big.union (interval (2*k) (2*k))).subset
    rintro e ⟨late,h⟩
    by_cases he : 4*k ≤ e
    · exact Or.inl ⟨he,h⟩
    · exact Or.inr ⟨late,by omega⟩

/-! ### Forgetting arbitrary cuts -/

private theorem crosses (h : ReachBack a k (e-k)) (late : k ≤ e)
    (c : PowEnd a e (a e) p) : e-a e*p < k := by
  apply Nat.lt_of_not_ge
  intro inside
  apply h
  rw [show k+(e-k) = e by omega]
  exact ⟨p, c, by have := c.2.1; omega⟩

theorem countReachBacks (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1)
    (hk : n ≤ k) : AtMost ((2*k+n+1)*k) (ReachBack a k) := by
  have hm : k-1+1 ≤ k := by omega
  have sq := countChildren hn H h1 hk hm (countSquares hn H h1 hk (k-1) (by omega))
  rw [show k-1+1 = k by omega] at sq
  have all := ((interval k (3*k)).union sq).union (countCubes hn H h1 k)
  have size : 3*k + (k-1)*(2*k) + k*n = (2*k+n+1)*k := by
    have diff := Nat.succ_mul (k-1) (2*k)
    rw [show (k-1).succ = k by omega, Nat.mul_comm k (2*k)] at diff
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm k n]
    omega
  rw [← size]
  apply all.image (fun e j => e = k+j)
  · intro e i j hi hj; omega
  · intro j h
    let e := k+j
    have late : k ≤ e := by dsimp [e]; omega
    refine ⟨e, ?_, rfl⟩
    by_cases early : e < 4*k
    · exact Or.inl (Or.inl ⟨late, by omega⟩)
    have rb : ReachBack a k (e-k) := by
      rwa [show e-k = j by dsimp [e]; omega]
    obtain ⟨p,c⟩ := (H e (by omega)).1
    have start := crosses rb late c
    have ge := ge_two H hn (by omega : n ≤ e) (h1 _ (by omega))
    by_cases high : 4 ≤ a e
    · have := highPowerSpan hn H h1 (by omega) high c
      omega
    rcases (show a e = 2 ∨ a e = 3 by omega) with two | three
    · refine Or.inl (Or.inr ⟨by omega, ?_⟩)
      intro q hq
      rw [← two] at hq ⊢
      exact crosses rb late hq
    · rw [three] at start c
      exact Or.inr ⟨p, by omega, c, start⟩

/-- T1 for an unrestricted seed, even after cutting at any later position. -/
theorem forgetsCut (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1)
    (hk : n ≤ k) : ∃ B, ∀ j, B < j → ¬ ReachBack a k j :=
  (countReachBacks hn H h1 hk).eventually

theorem forgetsSeed (hn : 1 ≤ n) (H : IsCurl a n) (h1 : ∀ j, n ≤ j → a j ≠ 1) :
    ∃ B, ∀ j, B < j → ¬ ReachBack a n j :=
  forgetsCut hn H h1 (Nat.le_refl _)

end Curling

#print axioms Curling.countReachBacks
