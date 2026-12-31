import Saddle.Restart
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Scalar budgets for stochastic recursive sliding

The level index `i` in the summand starts at one, as in Nguyen–Gasnikov (98).
Here `R` denotes the squared starting radius, `p.V` the variance, and `A` the
actual cumulative loop count. The target tolerance `ε` can be arbitrary.
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
open Real Finset Holder

/-- Summand of (98), including the exact operator and the variance term. -/
def k6 (p : TermData) (M R A : ℝ) (i : ℕ) :=
  (2 : ℝ) ^ ((i : ℝ) * (1 + p.v)) * p.H * R ^ ((1 + p.v) / 2) /
      ((1 + p.v) * A ^ ((1 + 3 * p.v) / 2)) +
    (2 : ℝ) ^ (i - 1) * M * R / A + (2 : ℝ) ^ i * √p.V * √R / √A

/-- The complete target budget (99). Sorting uses all four terms. -/
def budget (p : TermData) (M R ε : ℝ) :=
  1 + (p.H * R ^ ((1 + p.v) / 2) / ε) ^ (2 / (1 + 3 * p.v)) +
    M * R / ε + p.V * R / ε ^ 2

/-- One uniform multiplier works for every exponent and each of the three positions. -/
def factor : ℝ := 1048576

theorem factor_one : 1 ≤ factor := by norm_num [factor]

variable {R A M ε : ℝ} {i : ℕ}

theorem budget_one (p : TermData) (hm : 0 ≤ M) (hr : 0 < R) (he : 0 < ε) :
    1 ≤ budget p M R ε := by
  have := p.hn
  have := p.var
  unfold budget
  exact le_trans (le_add_of_nonneg_right (by positivity))
    (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))

private theorem holder_cost {a v H : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ H)
    (he : 0 < ε) (ha : 0 < a) (hi : i ≤ 3)
    (h : factor * (H / ε) ^ (2 / (1 + 3 * v)) ≤ a) :
    (2 : ℝ) ^ ((i : ℝ) * (1 + v)) * H / ((1 + v) * a ^ ((1 + 3 * v) / 2)) ≤ ε / 9 := by
  let β := (1 + 3 * v) / 2
  have hb : (1 : ℝ) / 2 ≤ β := by unfold β; linarith
  have hb' : 0 < β := by linarith
  have hf : 1024 ≤ factor ^ β := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le factor_one hb)
    rw [← sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by unfold factor; positivity)]
    norm_num [factor]
  have hb2 := Real.rpow_le_rpow (by unfold factor; positivity) h hb'.le
  change _ ≤ a ^ β at hb2
  rw [Real.mul_rpow (by unfold factor; positivity) (by positivity),
    ← Real.rpow_mul (by positivity), show 2 / (1 + 3 * v) * β = 1 by unfold β; field_simp,
    Real.rpow_one] at hb2
  have hH := (mul_le_mul_of_nonneg_right hf (div_nonneg hh he.le)).trans hb2
  rw [← mul_div_assoc, div_le_iff₀ he] at hH
  have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast hi
  have h2 : (2 : ℝ) ^ ((i : ℝ) * (1 + v)) ≤ 64 := by
    have hu : (i : ℝ) * (1 + v) ≤ (6 : ℕ) := by
      push_cast
      nlinarith
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu) ?_
    rw [Real.rpow_natCast]
    norm_num
  change _ / ((1 + v) * a ^ β) ≤ ε / 9
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h2 hh, hH, hh,
    show 0 ≤ ε * v * a ^ β by positivity]

private theorem noise_cost (p : TermData) (hr : 0 < R) (he : 0 < ε)
    (ha : 0 < A) (hi : i ≤ 3) (h : factor * (p.V * R / ε ^ 2) ≤ A) :
    (2 : ℝ) ^ i * √p.V * √R / √A ≤ ε / 9 := by
  have hv := p.var
  have h2 : (2 : ℝ) ^ i ≤ 8 :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi) (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)) (sqrt_nonneg _)) ?_
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt hv, Real.sq_sqrt hr.le, Real.sq_sqrt ha.le, div_pow]
  unfold factor at h
  linarith only [h, mul_nonneg hv hr.le]

/-- At most three active pairs give at most nine contributions. -/
theorem k6_le (p : TermData) (hm : 0 ≤ M) (hr : 0 < R) (he : 0 < ε)
    (hi : i ≤ 3) (h : factor * budget p M R ε ≤ A) :
    k6 p M R A i ≤ ε / 3 := by
  have hp := p.hn
  have hv := p.var
  have hf := zero_lt_one.trans_le factor_one
  have ha := (mul_pos hf (zero_lt_one.trans_le (budget_one p hm hr he))).trans_le h
  unfold budget at h
  have hb : 0 ≤ (p.H * R ^ ((1 + p.v) / 2) / ε) ^ (2 / (1 + 3 * p.v)) := by positivity
  have hm' : 0 ≤ M * R / ε := by positivity
  have hv' : 0 ≤ p.V * R / ε ^ 2 := by positivity
  have hx := holder_cost (H := p.H * R ^ ((1 + p.v) / 2)) p.vn p.vu
    (by positivity) he ha hi ((mul_le_mul_of_nonneg_left (by linarith) hf.le).trans h)
  have hy := noise_cost p hr he ha hi ((mul_le_mul_of_nonneg_left (by linarith) hf.le).trans h)
  have hmA : factor * (M * R / ε) ≤ A :=
    (mul_le_mul_of_nonneg_left (by linarith) hf.le).trans h
  rw [← mul_div_assoc, div_le_iff₀ he] at hmA
  have h2 : (2 : ℝ) ^ (i - 1) ≤ 8 :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show i - 1 ≤ 3 by omega)) (by norm_num)
  have hz : (2 : ℝ) ^ (i - 1) * M * R / A ≤ ε / 9 := by
    rw [div_le_iff₀ ha]
    unfold factor at hmA
    linarith only [hmA, mul_le_mul_of_nonneg_right h2 (mul_nonneg hm hr.le), mul_nonneg hm hr.le]
  unfold k6
  rw [mul_assoc ((2 : ℝ) ^ ((i : ℝ) * (1 + p.v))) p.H]
  linarith only [hx, hy, hz]

end Saddle.Stochastic.Sliding
