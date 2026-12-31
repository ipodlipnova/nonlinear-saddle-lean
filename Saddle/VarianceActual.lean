import Saddle.VarianceStop

/-!
# Appendix D.1 on the actual product space

These statements involve only the almost-sure occurrence of a stopping decision,
the integral of squared error at the first stop and the integral of the number
of observations taken before that stop. They do not assume convergence of
truncated runs, finite expected running time, or any information inequality.
-/

noncomputable section
namespace Saddle.Variance.Method
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {S : Type*} [MeasurableSpace S] (M : Method S) (ρ : Measure S)
variable {β : ℝ} {v : ℝ≥0}

private theorem timeout_bound (n : ℕ) (w : S × Tape) :
    M.run (fun _ ↦ 0) 0 1 n w ≤ 1 := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [run, add_zero]
    split
    · exact zero_le
    split <;> exact ih _

/-- Monotone convergence for a nonnegative payoff plus the charge
per query. Null sets of infinite executions are harmless. -/
theorem first_stop_integral {pay : S → ℝ≥0∞} (hp : Measurable pay) (fee : ℝ≥0∞)
    (ht : ∀ᵐ w ∂ρ.prod (noise β v), M.Terminates w) :
    (⨆ n, ∫⁻ s, M.trunc β v pay fee 0 n s ∂ρ) =
    ∫⁻ w, pay (M.state (M.time w) w).1 + (M.sampleCount w : ℝ≥0∞) * fee ∂ρ.prod (noise β v) := by
  have hm : Monotone (M.run pay fee 0) := fun _ _ h w ↦ M.run_mono pay fee w h
  simp_rw [← M.joint_run ρ β v hp]
  rw [← lintegral_iSup (M.measurable_run hp fee 0) hm]
  exact lintegral_congr_ae (ht.mono fun _ h ↦ M.run_limit pay fee h)

/-- The expected charge counts exactly the paid rounds before the actual first stop. -/
theorem calls_eq (ht : ∀ᵐ w ∂ρ.prod (noise β v), M.Terminates w) :
    M.calls ρ β v = ∫⁻ w, (M.sampleCount w : ℝ≥0∞) ∂ρ.prod (noise β v) := by
  simpa only [zero_add, mul_one, calls] using
    M.first_stop_integral ρ (pay := fun _ ↦ 0) measurable_const 1 ht

/-- The expected loss is computed at the actual first stop. -/
theorem risk_eq (μ : ℝ) (ht : ∀ᵐ w ∂ρ.prod (noise β v), M.Terminates w) :
    M.risk ρ μ β v =
      ∫⁻ w, ENNReal.ofReal (μ * (M.estimate w - β/μ) ^ 2) ∂ρ.prod (noise β v) := by
  simpa only [mul_zero, add_zero, risk, estimate, loss] using
    M.first_stop_integral ρ (M.measurable_loss μ β) 0 ht

variable [IsProbabilityMeasure ρ]

/-- From almost-sure termination on the seed/sample space to vanishing tails. -/
theorem stops_of_ae (ht : ∀ᵐ w ∂ρ.prod (noise β v), M.Terminates w) :
    M.Stops ρ β v := by
  have hh : ∀ᵐ w ∂ρ.prod (noise β v),
      Tendsto (fun n ↦ M.run (fun _ ↦ 0) 0 1 n w) atTop (𝓝 0) := by
    filter_upwards [ht] with w hw
    have hs := M.first_stop hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (M.time w)] with n hn
    simp only [M.run_at_hit (fun _ ↦ 0) 0 1 hs.1 hs.2 hn, mul_zero, add_zero]
  have h := tendsto_lintegral_of_dominated_convergence (μ := ρ.prod (noise β v))
    (f := fun _ ↦ 0) (fun _ ↦ 1) (M.measurable_run (pay := fun _ ↦ 0) measurable_const 0 1)
    (fun n ↦ Eventually.of_forall (M.timeout_bound n)) (by simp) hh
  simp_rw [M.joint_run ρ β v (pay := fun _ ↦ 0) measurable_const] at h
  simp only [lintegral_zero] at h
  exact h

/-- Almost-sure termination and the mean squared error criterion in the
one-dimensional problem. The measure includes the independent initial seed. -/
def Accurate (μ ε β : ℝ) (v : ℝ≥0) : Prop :=
  (∀ᵐ w ∂ρ.prod (noise β v), M.Terminates w) ∧
  (∫⁻ w, ENNReal.ofReal (μ * (M.estimate w - β/μ) ^ 2) ∂ρ.prod (noise β v)) ≤ ENNReal.ofReal ε

/-- Proposition D.1, with the stronger factor 1/4, as a statement on actual paths. -/
theorem actual_lower {μ ε Γ : ℝ} {v : ℝ≥0} (hμ : 0 < μ) (he : 0 < ε) (hv : 0 < v)
    (hr : ε ≤ Γ / 2)
    (ok : ∀ β : ℝ, β ^ 2 ≤ μ * Γ → M.Accurate ρ μ ε β v) :
    ∃ β : ℝ, β ^ 2 ≤ μ * Γ ∧ ENNReal.ofReal ((v : ℝ) / (4 * μ * ε)) ≤
      ∫⁻ w, (M.sampleCount w : ℝ≥0∞) ∂ρ.prod (noise β v) := by
  have H (b : ℝ) (hb : b ^ 2 ≤ μ * Γ) :
      M.Stops ρ b v ∧ M.risk ρ μ b v ≤ ENNReal.ofReal ε := by
    obtain ⟨ht, he'⟩ := ok b hb
    exact ⟨M.stops_of_ae ρ ht, (M.risk_eq ρ μ ht).le.trans he'⟩
  obtain ⟨b,hb,h⟩ := M.lower ρ hμ he hv hr H
  exact ⟨b, hb, h.trans (M.calls_eq ρ (ok b hb).1).le⟩

/-- Proposition D.1 in the paper's original notation and constant. -/
theorem actual_D1 {μ σ ε Γ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) (he : 0 < ε)
    (hr : ε ≤ Γ / 2)
    (ok : ∀ β : ℝ, β ^ 2 ≤ μ * Γ → M.Accurate ρ μ ε β ⟨σ ^ 2, sq_nonneg σ⟩) :
    ∃ β : ℝ, β ^ 2 ≤ μ * Γ ∧ ENNReal.ofReal ((σ ^ 2 / μ) / (8 * ε)) ≤
      ∫⁻ w, (M.sampleCount w : ℝ≥0∞) ∂ρ.prod (noise β ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hv : (0 : ℝ≥0) < ⟨σ ^ 2, sq_nonneg σ⟩ := NNReal.coe_pos.mp (sq_pos_of_pos hσ)
  obtain ⟨β, hβ, hb⟩ := M.actual_lower ρ hμ he hv hr ok
  refine ⟨β, hβ, le_trans (ENNReal.ofReal_le_ofReal ?_) hb⟩
  change σ ^ 2 / μ / (8 * ε) ≤ σ ^ 2 / (4 * μ * ε)
  field_simp
  nlinarith

end Saddle.Variance.Method
