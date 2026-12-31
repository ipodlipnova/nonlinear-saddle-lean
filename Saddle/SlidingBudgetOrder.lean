import Saddle.SlidingBudget

/-! # Exact Hölder sums under the dyadic restart schedule -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Real Finset Holder

variable {R ε : ℝ}

/-- Identity before replacing the finite geometric sum by its upper bound. -/
theorem geometric_identity (p : TermData) (hr : 0 < R) (S : ℕ) :
    order p R S * ((2 : ℝ) ^ theta p.v - 1) =
      term p (rad R S) - term p R := by
  induction S with
  | zero => simp [order, rad]
  | succ S ih =>
    have h : term p (rad R (S + 1)) = (2 : ℝ) ^ theta p.v * term p (rad R S) := by
      rw [term, rad_succ, Real.div_rpow (rad_pos hr _).le (by norm_num), term]
      rw [div_div_eq_mul_div]
      ring
    unfold order at *
    rw [sum_range_succ, add_mul, ih, h]
    ring

theorem term_power (p : TermData) (he : 0 < ε) :
    term p ε = (p.H ^ 2 / ε ^ (1 - p.v)) ^ (1 / (1 + 3 * p.v)) := by
  rw [Real.div_rpow (sq_nonneg _) (by positivity),
    ← Real.rpow_natCast_mul p.hn, ← Real.rpow_mul he.le]
  unfold term theta
  push_cast
  ring_nf

/-- The factor remains explicit as the exponent approaches one. -/
theorem geometric_bound (p : TermData) (hp : p.v < 1) (he : 0 < ε) (hr : ε < R) :
    order p R (stages R ε) ≤ (2 : ℝ) ^ theta p.v / ((2 : ℝ) ^ theta p.v - 1) *
      (p.H ^ 2 / ε ^ (1 - p.v)) ^ (1 / (1 + 3 * p.v)) := by
  have ht : 0 < theta p.v := div_pos (sub_pos.mpr hp) (by have := p.vn; positivity)
  have hq := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) ht)
  have hR := he.trans hr
  have hfinal := rad_pos hR (stages R ε)
  have hl := Real.rpow_le_rpow he.le (last_radius he hr).2.le ht.le
  rw [Real.mul_rpow (by norm_num) hfinal.le] at hl
  rw [← term_power p he, div_mul_eq_mul_div, le_div_iff₀ hq, geometric_identity p hR]
  refine (sub_le_self _ (term_nn p hR)).trans ?_
  unfold term
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hn := Real.rpow_nonneg p.hn (2 / (1 + 3 * p.v))
  linarith only [mul_le_mul_of_nonneg_left hl hn]

theorem smooth_order (p : TermData) (hp : p.v = 1) (R : ℝ) (S : ℕ) :
    order p R S = √p.H * S := by
  unfold order term theta
  rw [Real.sqrt_eq_rpow]
  norm_num [hp]
  ring

/-- Exact conversion of the Hölder sub-budget at tolerance `R/4`. -/
theorem scaled_term (p : TermData) (hr : 0 < R) :
    (p.H * R ^ ((1 + p.v) / 2) / (R / 4)) ^ (2 / (1 + 3 * p.v)) =
      (4 : ℝ) ^ (2 / (1 + 3 * p.v)) * term p R := by
  have hH := p.hn
  have hs : p.H * R ^ ((1 + p.v) / 2) / (R / 4) =
      4 * (p.H / R ^ ((1 - p.v) / 2)) := by
    have e : R ^ ((1 + p.v) / 2) * R ^ ((1 - p.v) / 2) = R := by
      rw [← Real.rpow_add hr, show (1 + p.v) / 2 + (1 - p.v) / 2 = 1 by ring,
        Real.rpow_one]
    rw [div_div_eq_mul_div, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 4 * p.H * e
  rw [hs, Real.mul_rpow (by norm_num) (by positivity),
    Real.div_rpow hH (by positivity), ← Real.rpow_mul hr.le,
    show (1 - p.v) / 2 * (2 / (1 + 3 * p.v)) = theta p.v by unfold theta; ring]
  rfl

theorem budget_stage (p : TermData) {M : ℝ} (hm : 0 ≤ M) (hr : 0 < R) :
    budget p M R (R / 4) ≤ 16 * (1 + term p R + M + p.V / R) := by
  have ht : 2 / (1 + 3 * p.v) ≤ 2 :=
    (div_le_iff₀ (by linarith [p.vn])).mpr (by linarith [p.vn])
  have h4 : (4 : ℝ) ^ (2 / (1 + 3 * p.v)) ≤ 16 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) ht).trans ?_
    rw [Real.rpow_two]
    norm_num
  rw [budget, scaled_term p hr, show M * R / (R / 4) = 4 * M by field_simp,
    show p.V * R / (R / 4) ^ 2 = 16 * (p.V / R) by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_right h4 (term_nn p hr), hm]

end Saddle.Stochastic.Sliding
