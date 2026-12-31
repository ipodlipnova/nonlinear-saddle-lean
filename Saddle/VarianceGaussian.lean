import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-point risk inequality for one Gaussian observation

The proof of Appendix D.1 here uses the affinity of two Gaussian densities
instead of the relative entropy of the complete transcript. In the induction,
the weights are square roots of the two likelihoods. This avoids any likelihood
ratio at an unbounded stopping time.
-/

noncomputable section
namespace Saddle.Variance

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Absence of further observations: complete the squares at an arbitrary estimate. -/
theorem report_bound (x b μ d p q : ℝ) (hμ : 0 < μ) (hd : d = b ^ 2 / μ) :
    ENNReal.ofReal (4 * p * q * d) ≤
      ENNReal.ofReal (p ^ 2) *
        (ENNReal.ofReal d + ENNReal.ofReal (μ * (x - b / μ) ^ 2)) +
      ENNReal.ofReal (q ^ 2) *
        (ENNReal.ofReal d + ENNReal.ofReal (μ * (x - -b / μ) ^ 2)) := by
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  rw [← ENNReal.ofReal_add hd0 (by positivity), ← ENNReal.ofReal_add hd0 (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg p), ← ENNReal.ofReal_mul (sq_nonneg q),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : d = μ * (b / μ) ^ 2 := by rw [hd]; field_simp
  rw [h, neg_div]
  linarith only [mul_nonneg hμ.le (sq_nonneg (p * (x - b/μ) + q * (b/μ))),
    mul_nonneg hμ.le (sq_nonneg (q * (x + b/μ) - p * (b/μ)))]

/-- Pointwise Gaussian affinity identity. -/
theorem gaussian_affinity (b x : ℝ) (v : ℝ≥0) :
    Real.sqrt (gaussianPDFReal (-b) v x) * Real.sqrt (gaussianPDFReal b v x) =
      Real.exp (-(b ^ 2) / (2 * v)) * gaussianPDFReal 0 v x := by
  have hn := gaussianPDFReal_nonneg (-b) v x
  rw [← Real.sqrt_mul hn, ← Real.sqrt_sq (show 0 ≤ Real.exp (-(b ^ 2) / (2 * v)) *
    gaussianPDFReal 0 v x from mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
  congr 1
  unfold gaussianPDFReal
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  push_cast
  ring_nf

/-- The nonnegative one-query penalty pays for the loss of affinity. -/
private theorem penalty (p q d b : ℝ) (v : ℝ≥0) (hd : 0 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ENNReal.ofReal (4 * p * q * d) ≤
      ENNReal.ofReal (4 * p * q * d * Real.exp (-(b ^ 2) / (2 * v))) +
      (ENNReal.ofReal (p ^ 2) + ENNReal.ofReal (q ^ 2)) * ENNReal.ofReal (d * (b ^ 2 / v)) := by
  rw [← ENNReal.ofReal_add (sq_nonneg p) (sq_nonneg q),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(b ^ 2) / (2 * v)))
    (show 0 ≤ 4 * p * q * d by positivity)
  have he : -(b ^ 2) / (2 * v) = -(b ^ 2 / v) / 2 := by ring
  rw [he] at h ⊢
  linarith only [h, mul_nonneg (sq_nonneg (p - q)) (show 0 ≤ d * (b ^ 2 / v) by positivity)]

private theorem weight (p m x : ℝ) (v : ℝ≥0) :
    ENNReal.ofReal ((p * Real.sqrt (gaussianPDFReal m v x)) ^ 2) =
      ENNReal.ofReal (p ^ 2) * gaussianPDF m v x := by
  rw [mul_pow, Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _),
    ENNReal.ofReal_mul (sq_nonneg p)]
  rfl

/-- Integrating one Bellman inequality with two different laws. The continuation
values may be infinite. No integrability of the call count is required. -/
theorem gaussian_step {A B : ℝ → ℝ≥0∞} (hA : Measurable A) (hB : Measurable B)
    {d b : ℝ} {v : ℝ≥0} (hd : 0 ≤ d) (hv : v ≠ 0)
    (ih : ∀ x p q : ℝ, 0 ≤ p → 0 ≤ q → ENNReal.ofReal (4 * p * q * d) ≤
      ENNReal.ofReal (p ^ 2) * A x + ENNReal.ofReal (q ^ 2) * B x)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ENNReal.ofReal (4 * p * q * d) ≤
      ENNReal.ofReal (p ^ 2) *
        ((∫⁻ x, A x ∂gaussianReal (-b) v) + ENNReal.ofReal (d * (b ^ 2 / v))) +
      ENNReal.ofReal (q ^ 2) *
        ((∫⁻ x, B x ∂gaussianReal b v) + ENNReal.ofReal (d * (b ^ 2 / v))) := by
  let c := ENNReal.ofReal (4 * p * q * d * Real.exp (-(b ^ 2) / (2 * v)))
  have point (x : ℝ) : c * gaussianPDF 0 v x ≤
      ENNReal.ofReal (p ^ 2) * (gaussianPDF (-b) v x * A x) +
      ENNReal.ofReal (q ^ 2) * (gaussianPDF b v x * B x) := by
    have hh := ih x (p * Real.sqrt (gaussianPDFReal (-b) v x))
      (q * Real.sqrt (gaussianPDFReal b v x)) (by positivity) (by positivity)
    rw [weight, weight, mul_assoc (ENNReal.ofReal (p ^ 2)),
      mul_assoc (ENNReal.ofReal (q ^ 2))] at hh
    refine le_trans ?_ hh
    unfold c
    rw [gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    rw [mul_assoc (4 * p * q * d), ← gaussian_affinity]
    ring
  have hh := lintegral_mono (μ := volume) point
  have mA := (measurable_gaussianPDF (-b) v).mul hA
  have mB := (measurable_gaussianPDF b v).mul hB
  rw [lintegral_const_mul c (measurable_gaussianPDF 0 v),
    lintegral_gaussianPDF_eq_one 0 hv, mul_one] at hh
  change c ≤ ∫⁻ x, ENNReal.ofReal (p ^ 2) * (gaussianPDF (-b) v * A) x +
    ENNReal.ofReal (q ^ 2) * (gaussianPDF b v * B) x at hh
  rw [lintegral_add_left (f := fun x ↦ ENNReal.ofReal (p ^ 2) * (gaussianPDF (-b) v * A) x)
    (measurable_const.mul mA),
    lintegral_const_mul _ mA, lintegral_const_mul _ mB] at hh
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hA,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hB]
  refine (penalty p q d b v hd hp hq).trans ((add_le_add_left hh _).trans ?_)
  exact le_of_eq (by ring)
end Saddle.Variance
