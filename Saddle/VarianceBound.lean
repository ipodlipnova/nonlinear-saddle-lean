import Saddle.VarianceMethod

/-!
# An adaptive two-point bound by backward induction and tail truncation

For every finite horizon and all nonnegative amplitudes p and q, the two
expected continuation values, with weights p² and q², sum to at least 4pqd.
At a paid round, update each amplitude with the square root of the corresponding
Gaussian density. At a free round the two states remain identical. Thus no
change of measure on an infinite sequence of observations is needed.
-/

noncomputable section
namespace Saddle.Variance.Method
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {S : Type*} [MeasurableSpace S] (M : Method S)

private theorem paid_value (μ β : ℝ) (v : ℝ≥0) (d c : ℝ≥0∞) (n : ℕ) {s : S}
    (hs : s ∉ M.halt) (hp : s ∈ M.paid) :
    M.value μ β v d c (n+1) s =
      (∫⁻ x, M.value μ β v d c n (M.update s x) ∂gaussianReal (-β) v) + c := by
  rw [M.integral_value (M.measurable_update s) (gaussianReal (-β) v)]
  simp only [value, trunc, if_neg hs, if_pos hp, add_zero, mul_add, mul_one, add_assoc]

/-- Auxiliary bound uniform in time, memory, and the two amplitude weights. -/
theorem finite_bound {μ b d : ℝ} {v : ℝ≥0} (hμ : 0 < μ) (hv : v ≠ 0) (hd : d = b ^ 2 / μ)
    (n : ℕ) (s : S) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ENNReal.ofReal (4 * p * q * d) ≤
      ENNReal.ofReal (p ^ 2) * M.value μ b v (ENNReal.ofReal d)
        (ENNReal.ofReal (d * (b ^ 2 / v))) n s +
      ENNReal.ofReal (q ^ 2) * M.value μ (-b) v (ENNReal.ofReal d)
        (ENNReal.ofReal (d * (b ^ 2 / v))) n s := by
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  induction n generalizing s p q with
  | zero =>
    simp only [value, trunc, add_zero, mul_zero, mul_one]
    rw [← ENNReal.ofReal_add hd0 hd0, ← ENNReal.ofReal_mul (sq_nonneg p),
      ← ENNReal.ofReal_mul (sq_nonneg q), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [mul_nonneg hd0 (sq_nonneg (p - q))])
  | succ n ih =>
    by_cases hs : s ∈ M.halt
    · simp only [value, trunc, if_pos hs, mul_zero, add_zero]
      exact report_bound (M.answer s) b μ d p q hμ hd
    by_cases hm : s ∈ M.paid
    · rw [M.paid_value _ _ _ _ _ _ hs hm, M.paid_value _ (-b) _ _ _ _ hs hm, neg_neg]
      apply gaussian_step _ _ hd0 hv _ hp hq
      · exact (M.measurable_value _ _ _ _ _ _).comp (M.measurable_update _)
      · exact (M.measurable_value _ _ _ _ _ _).comp (M.measurable_update _)
      · exact fun x ↦ ih (M.update s x)
    · simp only [value, trunc, if_neg hs, if_neg hm]
      exact ih (M.advance s) p q hp hq

variable (ρ : Measure S) [IsProbabilityMeasure ρ]

private theorem seed_bound (μ β : ℝ) (v : ℝ≥0) (d c : ℝ≥0∞) (n : ℕ) :
    (∫⁻ s, M.value μ β v d c n s ∂ρ) ≤
      d + M.risk ρ μ β v + d * M.tail ρ β v n + c * M.calls ρ β v := by
  rw [M.integral_value (f := fun s ↦ s) measurable_id ρ]
  unfold risk calls tail
  apply add_le_add
  · apply add_le_add_left
    apply add_le_add_right
    exact le_iSup (fun k ↦ ∫⁻ s, M.trunc β v (M.loss μ β) 0 0 k s ∂ρ) n
  · apply mul_le_mul_right
    exact le_iSup (fun k ↦ ∫⁻ s, M.trunc β v (fun _ ↦ 0) 1 0 k s ∂ρ) n

omit [IsProbabilityMeasure ρ] in
private theorem tendsto_seed_bound (μ β : ℝ) (v : ℝ≥0) {d : ℝ≥0∞} (hd : d ≠ ∞)
    (c : ℝ≥0∞) (h : M.Stops ρ β v) :
    Tendsto (fun n ↦ d + M.risk ρ μ β v + d * M.tail ρ β v n + c * M.calls ρ β v)
      atTop (𝓝 (d + M.risk ρ μ β v + c * M.calls ρ β v)) := by
  have ht := ENNReal.Tendsto.const_mul h (Or.inr hd)
  simpa only [mul_zero, add_zero] using
    (ht.const_add (d + M.risk ρ μ β v)).add_const (c * M.calls ρ β v)

/-- Two-point inequality for the actual stopping rule and any initial seed law. -/
theorem adaptive {μ b d : ℝ} {v : ℝ≥0} (hμ : 0 < μ) (hv : v ≠ 0)
    (hd : d = b ^ 2 / μ) (ht : M.Stops ρ b v) (ht' : M.Stops ρ (-b) v) :
    ENNReal.ofReal (4 * d) ≤
      ENNReal.ofReal d + M.risk ρ μ b v +
        ENNReal.ofReal (d * (b ^ 2 / v)) * M.calls ρ b v +
      (ENNReal.ofReal d + M.risk ρ μ (-b) v +
        ENNReal.ofReal (d * (b ^ 2 / v)) * M.calls ρ (-b) v) := by
  let c := ENNReal.ofReal (d * (b ^ 2 / v))
  refine ge_of_tendsto
    ((M.tendsto_seed_bound ρ μ b v ENNReal.ofReal_ne_top c ht).add
      (M.tendsto_seed_bound ρ μ (-b) v ENNReal.ofReal_ne_top c ht')) ?_
  refine Eventually.of_forall fun n ↦ ?_
  have h := lintegral_mono (μ := ρ)
    (fun s ↦ M.finite_bound hμ hv hd n s 1 1 zero_le_one zero_le_one)
  simp only [mul_one, one_pow, ENNReal.ofReal_one, one_mul, lintegral_const, measure_univ] at h
  rw [lintegral_add_left (M.measurable_value _ _ _ _ _ _)] at h
  exact h.trans (add_le_add (M.seed_bound ρ _ _ _ _ _ _) (M.seed_bound ρ _ _ _ _ _ _))

end Saddle.Variance.Method
