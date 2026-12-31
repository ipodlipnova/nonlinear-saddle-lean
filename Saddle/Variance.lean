import Saddle.VarianceBound

/-!
# Appendix D, Proposition D.1

The fresh observation has law N(-β,v). The hidden scalar β specifies the
quadratic μx²/2 - βx with minimizer β/μ. The seed distribution and transition
rules are common to both signs. The conclusion is symmetric in the two
composite oracles, since the argument uses only the paid scalar coordinate.
-/

noncomputable section
namespace Saddle.Variance
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The selected saddle coordinate is the unique minimizer of the quadratic. -/
theorem objective_min {μ : ℝ} (hμ : 0 < μ) (β x : ℝ) :
    μ / 2 * x ^ 2 - β * x - (μ / 2 * (β/μ) ^ 2 - β * (β/μ)) =
      μ / 2 * (x - β/μ) ^ 2 := by
  field_simp
  ring

namespace Method
variable {S : Type*} [MeasurableSpace S] (M : Method S)
variable (ρ : Measure S) [IsProbabilityMeasure ρ]

private theorem budget {μ ε : ℝ} {v : ℝ≥0} (hμ : 0 < μ) (he : 0 < ε) (hv : 0 < v)
    {r n : ℝ≥0∞} (hr : r ≤ ENNReal.ofReal ε)
    (hn : n < ENNReal.ofReal ((v : ℝ) / (4 * μ * ε))) :
    ENNReal.ofReal (2 * ε) + r + ENNReal.ofReal (2 * ε * (2 * μ * ε / v)) * n <
    ENNReal.ofReal (4 * ε) := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hc : 0 < 2 * ε * (2 * μ * ε / v) := by positivity
  have h := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top hn
  rw [← ENNReal.ofReal_mul hc.le, show 2 * ε * (2 * μ * ε / v) * (v / (4 * μ * ε)) = ε
    by field_simp; norm_num] at h
  refine lt_of_le_of_lt (add_le_add_left (add_le_add_right hr _) _) ?_
  rw [← ENNReal.ofReal_add (by positivity) he.le]
  refine lt_of_lt_of_eq (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top h) ?_
  rw [← ENNReal.ofReal_add (by positivity) he.le]
  congr 1
  ring

/-- One of the two test points already requires v/(4με) expected observations. -/
theorem two_point {μ ε b : ℝ} {v : ℝ≥0} (hμ : 0 < μ) (he : 0 < ε) (hv : 0 < v)
    (hb : b ^ 2 = 2 * μ * ε)
    (hp : M.Stops ρ b v ∧ M.risk ρ μ b v ≤ ENNReal.ofReal ε)
    (hm : M.Stops ρ (-b) v ∧ M.risk ρ μ (-b) v ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal ((v : ℝ) / (4 * μ * ε)) ≤ M.calls ρ b v ∨
    ENNReal.ofReal ((v : ℝ) / (4 * μ * ε)) ≤ M.calls ρ (-b) v := by
  have hd : 2 * ε = b ^ 2 / μ := by rw [hb]; field_simp
  have h := M.adaptive ρ hμ hv.ne' hd hp.1 hm.1
  rw [hb] at h
  by_contra! hsmall
  have ht := ENNReal.add_lt_add (budget hμ he hv hp.2 hsmall.1) (budget hμ he hv hm.2 hsmall.2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show 4 * ε + 4 * ε = 4 * (2 * ε) by ring] at ht
  exact ht.not_ge h

/-- Stronger constant under precisely the initial radius restriction in D.1. -/
theorem lower {μ ε Γ : ℝ} {v : ℝ≥0} (hμ : 0 < μ) (he : 0 < ε) (hv : 0 < v)
    (hr : ε ≤ Γ / 2)
    (ok : ∀ β : ℝ, β ^ 2 ≤ μ * Γ → M.Stops ρ β v ∧ M.risk ρ μ β v ≤ ENNReal.ofReal ε) :
    ∃ β : ℝ, β ^ 2 ≤ μ * Γ ∧ ENNReal.ofReal ((v : ℝ) / (4 * μ * ε)) ≤ M.calls ρ β v := by
  let b := Real.sqrt (2 * μ * ε)
  have hb : b ^ 2 = 2 * μ * ε := Real.sq_sqrt (by positivity)
  have hp : b ^ 2 ≤ μ * Γ := by rw [hb]; nlinarith
  have hm : (-b) ^ 2 ≤ μ * Γ := by rwa [neg_sq]
  rcases M.two_point ρ hμ he hv hb (ok b hp) (ok (-b) hm) with h | h
  · exact ⟨b, hp, h⟩
  · exact ⟨-b, hm, h⟩

/-- The displayed variance lower bound of Proposition D.1. Here μ and σ refer
to whichever coordinate is observed. No finite deterministic budget is assumed. -/
theorem appendix_D1 {μ σ ε Γ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (he : 0 < ε)
    (hr : ε ≤ Γ / 2)
    (ok : ∀ β : ℝ, β ^ 2 ≤ μ * Γ →
      M.Stops ρ β ⟨σ ^ 2, sq_nonneg σ⟩ ∧
      M.risk ρ μ β ⟨σ ^ 2, sq_nonneg σ⟩ ≤ ENNReal.ofReal ε) :
    ∃ β : ℝ, β ^ 2 ≤ μ * Γ ∧
      ENNReal.ofReal ((σ ^ 2 / μ) / (8 * ε)) ≤ M.calls ρ β ⟨σ ^ 2, sq_nonneg σ⟩ := by
  have hv : (0 : ℝ≥0) < ⟨σ ^ 2, sq_nonneg σ⟩ := NNReal.coe_pos.mp (sq_pos_of_pos hσ)
  obtain ⟨β, hβ, hb⟩ := M.lower ρ hμ he hv hr ok
  refine ⟨β, hβ, le_trans (ENNReal.ofReal_le_ofReal ?_) hb⟩
  change σ ^ 2 / μ / (8 * ε) ≤ σ ^ 2 / (4 * μ * ε)
  field_simp
  nlinarith

end Method
end Saddle.Variance
