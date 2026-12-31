import Saddle.VarianceActual
import Saddle.Holder
import Saddle.SaddlePoint

/-!
# The scalar Gaussian experiment as a saddle-point instance

The lower bound applies to each of the two players. The unused coordinate may
even have extra information since its squared error is nonnegative.
-/

noncomputable section
namespace Saddle.Variance
open MeasureTheory ProbabilityTheory Saddle.Oracle
open scoped ENNReal NNReal RealInnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y]

/-- Linear remainder with zero Hölder constant at every exponent. -/
theorem affine_data (β : ℝ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    Holder.Data (fun x : ℝ ↦ -β * x) (fun _ ↦ -β) v 0 := by
  refine ⟨?_,?_,h0,h1,le_rfl⟩
  · intro x y
    rw [Real.inner_apply]
    linarith
  · intro _ _ _
    simp

/-- Each paid call is unbiased, with exactly the stated variance. -/
theorem gaussian_moments (β : ℝ) (v : ℝ≥0) :
    (∫ x, x ∂gaussianReal (-β) v) = -β ∧
    (∫ x, (x - -β)^2 ∂gaussianReal (-β) v) = (v : ℝ) := by
  refine ⟨integral_id_gaussianReal,?_⟩
  have h := variance_fun_id_gaussianReal (μ := -β) (v := v)
  rwa [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at h

def problem (μ ν β x : ℝ) (y : Y) := μ/2*x^2 - β*x - ν/2*‖y‖^2

theorem saddle {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (β : ℝ) :
    SaddleAt (problem μ ν β) (pair (β/μ) (0:Y)) := by
  intro x y
  change problem μ ν β (β/μ) y ≤ problem μ ν β (β/μ) (0:Y) ∧
    problem μ ν β (β/μ) (0:Y) ≤ problem μ ν β x (0:Y)
  simp only [problem,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  exact ⟨sub_le_self _ (by positivity),by
    linarith only [objective_min hμ β x, mul_nonneg (half_pos hμ).le (sq_nonneg (x-β/μ))]⟩

theorem swapped_saddle {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (β : ℝ) :
    SaddleAt (fun x y ↦ -problem μ ν β y x) (pair (0:Y) (β/μ)) := by
  intro x y
  obtain ⟨h1,h2⟩ := saddle hμ hν β y x
  exact ⟨neg_le_neg h2,neg_le_neg h1⟩

namespace Method
variable {S : Type*} [MeasurableSpace S] (M : Method S)
variable (ρ : Measure S) [IsProbabilityMeasure ρ]

def saddleAccuracy (other : S × Tape → Y) (μ ν ε β : ℝ) (v : ℝ≥0) : Prop :=
  (∀ᵐ w ∂ρ.prod (noise β v), M.Terminates w) ∧
    (∫⁻ w, ENNReal.ofReal (μ * (M.estimate w - β/μ)^2 + ν * ‖other w‖^2)
      ∂ρ.prod (noise β v)) ≤ ENNReal.ofReal ε

/-- D.1 for both oracle labels, with the full weighted error criterion.
The witness includes the radius bound and both player orderings. -/
theorem saddle_D1 {μ ν σ ε Γ : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hσ : 0 < σ) (he : 0 < ε) (hr : ε ≤ Γ/2) (other : S × Tape → Y)
    (ok : ∀ β : ℝ, β^2 ≤ μ * Γ →
      M.saddleAccuracy ρ other μ ν ε β ⟨σ^2, sq_nonneg σ⟩) :
    ∃ β : ℝ, β^2 ≤ μ * Γ ∧ μ * (β/μ)^2 ≤ Γ ∧
      SaddleAt (problem μ ν β) (pair (β/μ) (0:Y)) ∧
      SaddleAt (fun x y ↦ -problem μ ν β y x) (pair (0:Y) (β/μ)) ∧
      ENNReal.ofReal ((σ^2/μ)/(8*ε)) ≤
        ∫⁻ w, (M.sampleCount w : ℝ≥0∞) ∂ρ.prod (noise β ⟨σ^2, sq_nonneg σ⟩) := by
  have acc (β : ℝ) (hb : β^2 ≤ μ*Γ) : M.Accurate ρ μ ε β ⟨σ^2, sq_nonneg σ⟩ := by
    obtain ⟨ht,h⟩ := ok β hb
    refine ⟨ht,le_trans (lintegral_mono ?_) h⟩
    exact fun w ↦ ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  obtain ⟨β,hb,hc⟩ := M.actual_D1 ρ hμ hσ he hr acc
  refine ⟨β,hb,?_,saddle hμ hν β,swapped_saddle hμ hν β,hc⟩
  field_simp
  nlinarith

end Method
end Saddle.Variance
