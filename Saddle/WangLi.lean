import Saddle.WLRate
import Saddle.WLStop

/-!
Corollary 9.4. Euclidean accuracy in the coordinates supplied to the algorithm.
The parameter R is fixed before the rule is chosen and is the exact initial distance.
The instance is independent of the random seed. There is no restriction on query norms.
-/
noncomputable section
namespace Saddle.PaperCheck
open Saddle.Oracle Saddle.Hard Saddle.Hard.Sample MeasureTheory Real
open scoped ENNReal

/-- Uniform fixed-radius lower bound with the coefficient from Table 1. -/
theorem sphere_price :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (R δ : ℝ), 0 < R → 0 < δ → δ ≤ R/2 →
      AbsolutePrice B R δ (rescaled B * multiplier B (δ/R) / K) := by
  obtain ⟨C,hC,h⟩ := wl_rate
  refine ⟨32*C, by positivity, ?_⟩
  intro B R δ hR hd hu
  have he := div_pos hd hR
  have hh : δ / R ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
  obtain ⟨T,law,hb⟩ := h B _ he hh
  have hm : rescaled B ≤ Full.complexity B :=
    (max_compare (div_pos (B.hx.trans_le B.hLx) B.hx).le
      (div_pos (B.hy.trans_le B.hLy) B.hy).le (div_nonneg B.hxy (sqrt_nonneg _))).1
  have hf : 0 ≤ multiplier B (δ/R) := zero_le_one.trans (factor_bounds _ _ _ he hh).1
  have hp : rescaled B * multiplier B (δ/R) / (32*C) ≤ ((T:ℝ)+1)/32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(mul_le_mul_of_nonneg_right hm hf).trans hb]
  simpa only [div_mul_cancel₀ _ hR.ne'] using law.charge hR he hp

/-- Absolute Euclidean precision for value-and-gradient queries. All three stopping
guarantees of (9.1) are allowed, even if the guarantee is required only on the sphere
of radius R and only for smooth inputs. The logarithm is retained in the large regime. -/
theorem wang_li_lower :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (R δ : ℝ), 0 < R → 0 < δ → δ ≤ R/2 →
      let L := if 4 ≤ max (max (B.Lx/B.μx) (B.Ly/B.μy)) (B.Lxy / √(B.μx*B.μy))
               then 2 * log (R/δ) else 1
      ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
        (P : Ω → Rules d) (N : Full (V d) (V d) B → Ω → ℕ), FiniteHistory P →
        (∀ w r, SmoothPayoff w.F → SaddleAt w.F r → ‖r‖ = R →
          Succeeds P σ (fullInfo w) (N w) (fun z ↦ ‖z - r‖) δ) →
        ∃ w r, SmoothPayoff w.F ∧ SaddleAt w.F r ∧ ‖r‖ = R ∧
          ENNReal.ofReal (rescaled B * L / K) < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ := by
  obtain ⟨K,hK,h⟩ := sphere_price
  refine ⟨K,hK,?_⟩
  intro B R δ hR hd hu L
  obtain ⟨d,hp⟩ := h B R δ hR hd hu
  refine ⟨d, ?_⟩
  intro Ω _ σ _ P N hj hs
  have hh : multiplier B (δ/R) = L := by
    unfold multiplier factor L
    rw [one_div, inv_div]
  rw [← hh]
  exact hp Ω σ P N ((joint_iff_finite P).mpr hj) hs

end Saddle.PaperCheck
