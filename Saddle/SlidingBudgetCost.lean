import Saddle.SlidingBudgetOrder
import Saddle.SlidingBudgetRound

/-!
# Costs of the rounded schedule over all restarts

Each stage has its own sorting permutation. The counts below are pulled back to
the original component labels before summing, so neither the other exponents nor
the other variances enter a component's price.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Real Finset Holder

variable {k : ℕ} {R ε : ℝ}

/-- The product at the level where the original pair `i` is used. -/
def calls (p : Fin k → TermData) (M : Fin k → ℝ) (r : ℝ) (i : Fin k) :=
  count (schedule p M r (r / 4)) (((rank p M r (r / 4)).symm i).val + 1)

def total (p : Fin k → TermData) (M : Fin k → ℝ) (R ε : ℝ) (i : Fin k) :=
  ∑ s ∈ range (stages R ε), calls p M (rad R s) i

/-- All three kinds of contributions at one restart, in original component order. -/
theorem stage_count (p : Fin k → TermData) (M : Fin k → ℝ)
    (hm : ∀ i, 0 ≤ M i) (hr : 0 < R) (i : Fin k) :
    (calls p M R i : ℝ) ≤ 32 * factor *
      (1 + term (p i) R + M i + (p i).V / R) := by
  let j := (rank p M R (R / 4)).symm i
  have hc := (count_bounds p M hm hr (show 0 < R / 4 by positivity) j).2
  have ht : rank p M R (R / 4) j = i := Equiv.apply_symm_apply _ _
  rw [ht] at hc
  refine hc.trans ?_
  unfold targets
  have hs := budget_stage (p i) (hm i) hr
  linarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans factor_one)]

/-- Aggregation of actual products. The cost of the operator is at most twice this. -/
theorem total_count (p : Fin k → TermData) (M : Fin k → ℝ)
    (hm : ∀ i, 0 ≤ M i) (he : 0 < ε) (hr : ε < R) (i : Fin k) :
    (total p M R ε i : ℝ) ≤ 32 * factor *
      ((1 + M i) * stages R ε + order (p i) R (stages R ε) + 2 * (p i).V / ε) := by
  unfold total
  rw [Nat.cast_sum]
  refine (sum_le_sum (s := range (stages R ε)) (fun s _ ↦
    stage_count p M hm (rad_pos (he.trans hr) s) i)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold factor; positivity)
  have heq (s : ℕ) : (p i).V / rad R s = (p i).V * (1 / rad R s) := by ring
  simp only [heq, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  unfold order
  rw [show 2 * (p i).V / ε = (p i).V * (2 / ε) by ring]
  linarith only [mul_le_mul_of_nonneg_left (inv_sum he hr).le (p i).var]

/-- Function calls for an original composite pair. -/
theorem objective_count (p : Fin k → TermData) (M : Fin k → ℝ)
    (hm : ∀ i, 0 ≤ M i) (he : 0 < ε) (hr : ε < R) (i : Fin k) (hi : M i = 0) :
    (total p M R ε i : ℝ) ≤ 64 * factor *
      (stages R ε + order (p i) R (stages R ε) + (p i).V / ε) := by
  have hc := total_count p M hm he hr i
  rw [hi] at hc
  have ho : 0 ≤ order (p i) R (stages R ε) :=
    sum_nonneg fun s _ ↦ term_nn _ (rad_pos (he.trans hr) s)
  unfold factor at *
  rw [mul_div_assoc] at hc
  linarith only [hc, ho, Nat.cast_nonneg (α := ℝ) (stages R ε)]

/-- Exact coupling calls for the pair with the unit quadratic. -/
theorem operator_count (p : Fin k → TermData) (M : Fin k → ℝ)
    (hm : ∀ i, 0 ≤ M i) (he : 0 < ε) (hr : ε < R) (i : Fin k)
    (hv : (p i).v = 1) (hh : (p i).H = 1) (hV : (p i).V = 0) :
    2 * (total p M R ε i : ℝ) ≤ 128 * factor * ((1 + M i) * stages R ε) := by
  have hc := total_count p M hm he hr i
  rw [smooth_order _ hv, hh, Real.sqrt_one, hV, mul_zero, zero_div] at hc
  unfold factor at *
  linarith only [hc, mul_nonneg (hm i) (Nat.cast_nonneg (α := ℝ) (stages R ε))]

/-- Right side of (98) for the actual permutation and counts. -/
def estimate (p : Fin k → TermData) (M : Fin k → ℝ) (r : ℝ) : ℝ :=
  let σ := rank p M r (r / 4)
  let T := schedule p M r (r / 4)
  ∑ i : Fin k, k6 (p (σ i)) (M (σ i)) r (count T (i.val + 1)) (i.val + 1)

/-- The scalar part of the restart argument. The only analytic input is the
fixed-comparator estimate (98) and the conversion from gap to squared distance. -/
theorem accuracy_of_k6 (p : Fin k → TermData) (M : Fin k → ℝ) (hk : k ≤ 3)
    (hm : ∀ i, 0 ≤ M i) (he : 0 < ε) (hr : ε < R)
    {e gap : ℕ → ℝ} (h0 : e 0 ≤ R)
    (hg : ∀ s < stages R ε, e (s + 1) / 2 ≤ gap s)
    (hc : ∀ s < stages R ε, e s ≤ rad R s → gap s ≤ estimate p M (rad R s)) :
    e (stages R ε) ≤ ε := by
  refine restart he hr h0 fun s hs h ↦ ?_
  have hpos := rad_pos (he.trans hr) s
  have hb : estimate p M (rad R s) ≤ rad R s / 4 :=
    (k7 p M hk hm hpos (by positivity)).2.2
  linarith only [hg s hs, hc s hs h, hb]

end Saddle.Stochastic.Sliding
