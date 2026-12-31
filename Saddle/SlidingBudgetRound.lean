import Saddle.SlidingBudget

/-! # Constructing the integer loop lengths after sorting complete budgets -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Real Finset

/-- Rounding uses the current cumulative count. -/
def loop (b : ℝ) (a : ℕ) := max 1 ⌈b / a⌉₊

def cumulative (b : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => cumulative b j * loop (b j) (cumulative b j)

def loops (b : ℕ → ℝ) (j : ℕ) := loop (b j) (cumulative b j)

def count (T : ℕ → ℕ) (j : ℕ) := ∏ r ∈ range j, T r

theorem loops_pos (b : ℕ → ℝ) (j : ℕ) : 0 < loops b j := show 1 ≤ max 1 _ from le_max_left 1 _

theorem count_eq (b : ℕ → ℝ) (j : ℕ) : count (loops b) j = cumulative b j := by
  induction j with
  | zero => simp [count, cumulative]
  | succ j ih =>
    unfold count at *
    rw [prod_range_succ, ih, cumulative]
    rfl

theorem cumulative_pos (b : ℕ → ℝ) (j : ℕ) : 0 < cumulative b j := by
  rw [← count_eq]
  exact prod_pos fun i _ ↦ loops_pos b i

private theorem round_bounds {a : ℕ} (ha : 0 < a) {b : ℝ} (hb : 1 ≤ b) (hu : (a : ℝ) ≤ 2 * b) :
    b ≤ ((a * loop b a : ℕ) : ℝ) ∧ ((a * loop b a : ℕ) : ℝ) ≤ 2 * b := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < b := zero_lt_one.trans_le hb
  rw [Nat.cast_mul]
  constructor
  · have h : b / a ≤ (loop b a : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ ha', mul_comm] at h
    exact h
  rcases le_total b (a : ℝ) with h | h
  · have hc : ⌈b / a⌉₊ ≤ 1 :=
      Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact (div_le_one ha').mpr h)
    simpa [loop, max_eq_left hc] using hu
  have ht : (loop b a : ℝ) ≤ b / a + 1 := by
    rw [loop, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith [div_pos hb' ha'])
      (Nat.ceil_lt_add_one (by positivity)).le
  refine (mul_le_mul_of_nonneg_left ht ha'.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ ha'.ne', mul_one]
  linarith

variable {k : ℕ} {R ε : ℝ}

def targets (p : Fin k → TermData) (M : Fin k → ℝ) (R ε : ℝ) (i : Fin k) :=
  budget (p i) (M i) R ε

def rank (p : Fin k → TermData) (M : Fin k → ℝ) (R ε : ℝ) :=
  Tuple.sort (targets p M R ε)

def sorted (p : Fin k → TermData) (M : Fin k → ℝ) (R ε : ℝ) (j : ℕ) :=
  if h : j < k then factor * targets p M R ε (rank p M R ε ⟨j,h⟩) else 1

/-- The selected sequence of positive integer lengths, in sorted order. -/
def schedule (p : Fin k → TermData) (M : Fin k → ℝ) (R ε : ℝ) :=
  loops (sorted p M R ε)

theorem sorted_mono (p : Fin k → TermData) (M : Fin k → ℝ) (R ε : ℝ) :
    Monotone (targets p M R ε ∘ rank p M R ε) := Tuple.monotone_sort _

private theorem sorted_bounds (p : Fin k → TermData) (M : Fin k → ℝ)
    (hm : ∀ i, 0 ≤ M i) (hr : 0 < R) (he : 0 < ε) (j : ℕ) (hj : j < k) :
    let b := sorted p M R ε
    b j ≤ (cumulative b (j + 1) : ℝ) ∧ (cumulative b (j + 1) : ℝ) ≤ 2 * b j := by
  let b := sorted p M R ε
  have h1 (i : ℕ) (hi : i < k) : 1 ≤ b i := by
    rw [show b i = factor * targets p M R ε (rank p M R ε ⟨i,hi⟩) by
      exact dif_pos hi]
    exact one_le_mul_of_one_le_of_one_le factor_one (budget_one _ (hm _) hr he)
  change b j ≤ (cumulative b (j + 1) : ℝ) ∧ _
  induction j with
  | zero =>
    rw [cumulative]
    exact round_bounds (cumulative_pos b 0) (h1 0 hj) (by
      rw [cumulative, Nat.cast_one]
      linarith [h1 0 hj])
  | succ j ih =>
    rw [cumulative]
    have hj' : j < k := by omega
    refine round_bounds (cumulative_pos b (j + 1)) (h1 _ hj) ((ih hj').2.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hsort := sorted_mono p M R ε
      (show (⟨j,hj'⟩ : Fin k) ≤ ⟨j + 1,hj⟩ from Nat.le_succ j)
    unfold b sorted
    rw [dif_pos hj', dif_pos hj]
    exact mul_le_mul_of_nonneg_left hsort (zero_le_one.trans factor_one)

/-- The actual products meet both budget bounds for every sorted component. -/
theorem count_bounds (p : Fin k → TermData) (M : Fin k → ℝ)
    (hm : ∀ i, 0 ≤ M i) (hr : 0 < R) (he : 0 < ε) (i : Fin k) :
    let B := targets p M R ε (rank p M R ε i)
    let A := count (schedule p M R ε) (i.val + 1)
    factor * B ≤ (A : ℝ) ∧ (A : ℝ) ≤ 2 * (factor * B) := by
  have h := sorted_bounds p M hm hr he i.val i.isLt
  dsimp only [schedule]
  rw [count_eq]
  dsimp only at h
  rwa [show sorted p M R ε i.val = factor * targets p M R ε (rank p M R ε i) by
    exact dif_pos i.isLt] at h

/-- Sum of (98) at the rounded counts, for any number of active pairs up to three. -/
theorem k7 (p : Fin k → TermData) (M : Fin k → ℝ) (hk : k ≤ 3)
    (hm : ∀ i, 0 ≤ M i) (hr : 0 < R) (he : 0 < ε) :
    let σ := rank p M R ε
    let T := schedule p M R ε
    (∀ i, 0 < T i) ∧
    (∀ i : Fin k, (count T (i.val + 1) : ℝ) ≤ 2 * (factor * targets p M R ε (σ i))) ∧
    (∑ i : Fin k, k6 (p (σ i)) (M (σ i)) R (count T (i.val + 1)) (i.val + 1)) ≤ ε := by
  refine ⟨loops_pos _, fun i ↦ (count_bounds p M hm hr he i).2, ?_⟩
  refine (sum_le_sum (g := fun _ ↦ ε / 3) fun i _ ↦
    k6_le _ (hm _) hr he (Nat.le_trans i.isLt hk) (count_bounds p M hm hr he i).1).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right hk' he.le]

end Saddle.Stochastic.Sliding
