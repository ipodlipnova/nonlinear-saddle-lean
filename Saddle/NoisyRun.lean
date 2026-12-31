import Saddle.NoisyEnergy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Appendix D.2: stochastic energy estimate

Induction uses an integrable majorant for the augmented energy. This avoids
assuming any higher moment of the iterates or integrability of the potential.
Only the two predictable factors must be measurable before the oracle call.
-/

noncomputable section
namespace Saddle.Noisy
open scoped RealInnerProductSpace
open MeasureTheory
open Saddle.Energy (State mass)

variable {Ω X Y : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The variance parameter is the second moment bound, not its square root. -/
structure Noise (μ : Measure Ω) (m : MeasurableSpace Ω) (a : Ω → X) (v : ℝ) : Prop where
  sq : MemLp a 2 μ
  mean : μ[a | m] =ᵐ[μ] 0
  variance : (∫ ω, ‖a ω‖ ^ 2 ∂μ) ≤ v

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a x : Ω → X} {v : ℝ}

omit [CompleteSpace X] in
/-- Convert the conditional oracle contract to the two moment facts used below. -/
theorem Noise.of_conditional (hm : m ≤ mΩ) (ha : MemLp a 2 μ) (hc : μ[a | m] =ᵐ[μ] 0)
    (hv : ∀ᵐ ω ∂μ, (μ[fun ω ↦ ‖a ω‖ ^ 2 | m]) ω ≤ v) : Noise μ m a v := by
  refine ⟨ha, hc, ?_⟩
  rw [← integral_condExp hm]
  simpa using integral_mono_ae integrable_condExp (integrable_const v) hv

/-- The martingale difference paired with a predictable square-integrable vector. -/
theorem Noise.test (ha : Noise μ m a v) (hm : m ≤ mΩ)
    (hx : AEStronglyMeasurable[m] x μ) (hi : Integrable (fun ω ↦ ‖x ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪a ω, x ω⟫) μ ∧ (∫ ω, ⟪a ω, x ω⟫ ∂μ) = 0 := by
  have hx' := hx.mono hm
  have h2 := (memLp_two_iff_integrable_sq_norm hx').mpr hi
  have hprod : Integrable (fun ω ↦ ⟪a ω, x ω⟫) μ := by
    refine (ha.sq.norm.integrable_mul h2.norm).mono'
      (ha.sq.aestronglyMeasurable.inner hx') ?_
    exact ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
  refine ⟨hprod, ?_⟩
  have he := condExp_bilin_of_aestronglyMeasurable_right (innerSL ℝ) hx hprod
    (ha.sq.integrable (by norm_num))
  rw [← integral_condExp hm, ← integral_zero Ω ℝ]
  apply integral_congr_ae
  filter_upwards [he, ha.mean] with ω h₁ h₂
  change (μ[fun ω ↦ ⟪a ω, x ω⟫ | m]) ω = ⟪(μ[a | m]) ω, x ω⟫ at h₁
  simpa only [h₂, Pi.zero_apply, inner_zero_left] using h₁

/-- A stochastic series of explicit outer steps. Once the two errors are fixed,
the inner solver is allowed to be any measurable solver meeting the residual
test, even one whose choice depends on both errors. -/
structure Run (F : Problem X Y) (μ : Measure Ω) (B vp vq : ℝ)
    (z : ℕ → Ω → State X Y) (k : ℕ) : Prop where
  init : Integrable (fun ω ↦ errorSq F (z 0 ω)) μ
  start : ∀ᵐ ω ∂μ, (z 0 ω).u = (z 0 ω).b ∧ (z 0 ω).v = (z 0 ω).y
  output : AEStronglyMeasurable (fun ω ↦ errorSq F (z k ω)) μ
  steps : ∀ j < k, ∃ (m : MeasurableSpace Ω) (a : Ω → X) (b : Ω → Y),
    m ≤ mΩ ∧ AEStronglyMeasurable[m] (fun ω ↦ (z j ω).u - F.xs) μ ∧
    AEStronglyMeasurable[m] (fun ω ↦ (z j ω).v - F.ys) μ ∧
    Noise (mΩ := mΩ) μ m a vp ∧ Noise (mΩ := mΩ) μ m b vq ∧
    ∀ᵐ ω ∂μ, ∃ h ξ r d, Step F B (mass (j + 1)) (j + 1 : ℝ)
      (z j ω) (z (j + 1) ω) h ξ r d (a ω) (b ω)

variable {B A i vp vq : ℝ} {F : Problem X Y} {z : ℕ → Ω → State X Y} {k : ℕ}

/-- An integrable upper bound for both the energy and the averaged output error. -/
private def Covers (F : Problem X Y) (μ : Measure Ω) (B A : ℝ) (s : Ω → State X Y)
    (U : Ω → ℝ) : Prop :=
  Integrable U μ ∧ ∀ᵐ ω ∂μ, augmented F B A (s ω) ≤ U ω

omit [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure μ] in
private theorem Covers.controls {U : Ω → ℝ} {s : Ω → State X Y}
    (hu : Covers F μ B A s U) (hB : 0 < B) (hA : 0 ≤ A) :
    ∀ᵐ ω ∂μ, A / 2 * errorSq F (s ω) ≤ U ω ∧
      B / 2 * ‖(s ω).u - F.xs‖ ^ 2 ≤ U ω ∧ B * ‖(s ω).v - F.ys‖ ^ 2 ≤ U ω := by
  filter_upwards [hu.2] with ω hω
  have h := (augmented_lower F (s ω) hA).trans hω
  have hx : 0 ≤ A / 2 * errorSq F (s ω) := by unfold errorSq; positivity
  have hy : 0 ≤ B / 2 * ‖(s ω).u - F.xs‖ ^ 2 := by positivity
  have hz : 0 ≤ B * ‖(s ω).v - F.ys‖ ^ 2 := by positivity
  exact ⟨by linarith only [h, hy, hz], by linarith only [h, hx, hz],
    by linarith only [h, hx, hy]⟩

omit [IsProbabilityMeasure μ] in
private theorem majorized {U f : Ω → ℝ} {c : ℝ} (hc : 0 < c) (hu : Integrable U μ)
    (hf : AEStronglyMeasurable f μ) (hn : ∀ ω, 0 ≤ f ω)
    (hd : ∀ᵐ ω ∂μ, c * f ω ≤ U ω) : Integrable f μ := by
  refine (hu.div_const c).mono_nonneg hf (ae_of_all _ hn) ?_
  filter_upwards [hd] with ω hω
  exact (le_div_iff₀' hc).mpr hω

private theorem Noise.payment (ha : Noise μ m a v) (hm : m ≤ mΩ)
    (hx : AEStronglyMeasurable[m] x μ) (hxi : Integrable (fun ω ↦ ‖x ω‖ ^ 2) μ)
    {c : ℝ} (hc : 0 ≤ c) (i : ℝ) :
    Integrable (fun ω ↦ c * ‖a ω‖ ^ 2 - i * ⟪a ω, x ω⟫) μ ∧
    (∫ ω, c * ‖a ω‖ ^ 2 - i * ⟪a ω, x ω⟫ ∂μ) ≤ c * v := by
  obtain ⟨hi, hzero⟩ := ha.test hm hx hxi
  have hs := (memLp_two_iff_integrable_sq_norm ha.sq.aestronglyMeasurable).mp ha.sq
  refine ⟨(hs.const_mul c).sub (hi.const_mul i), ?_⟩
  rw [integral_sub (hs.const_mul c) (hi.const_mul i), integral_const_mul, integral_const_mul,
    hzero, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left ha.variance hc

private theorem Covers.advance {U : Ω → ℝ} {s t : Ω → State X Y} {b : Ω → Y}
    (hu : Covers F μ B (A - i) s U) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A)
    (hm : m ≤ mΩ) (hx : AEStronglyMeasurable[m] (fun ω ↦ (s ω).u - F.xs) μ)
    (hy : AEStronglyMeasurable[m] (fun ω ↦ (s ω).v - F.ys) μ)
    (ha : Noise μ m a vp) (hb : Noise μ m b vq)
    (steps : ∀ᵐ ω ∂μ, ∃ h ξ r d, Step F B A i (s ω) (t ω) h ξ r d (a ω) (b ω)) :
    ∃ V, Covers F μ B A t V ∧
      (∫ ω, V ω ∂μ) ≤ (∫ ω, U ω ∂μ) + A * ((4 * vp + 2 * vq) / B + F.p.δ + F.q.δ) := by
  have hctrl := hu.controls hB hAi
  have hxi : Integrable (fun ω ↦ ‖(s ω).u - F.xs‖ ^ 2) μ :=
    majorized (show 0 < B / 2 by positivity) hu.1 ((hx.mono hm).norm.pow 2)
      (fun _ ↦ sq_nonneg _) (hctrl.mono fun _ h ↦ h.2.1)
  have hyi : Integrable (fun ω ↦ ‖(s ω).v - F.ys‖ ^ 2) μ :=
    majorized hB hu.1 ((hy.mono hm).norm.pow 2) (fun _ ↦ sq_nonneg _)
      (hctrl.mono fun _ h ↦ h.2.2)
  obtain ⟨hP, hP'⟩ := ha.payment hm hx hxi (show 0 ≤ 4 * A / B by positivity) i
  obtain ⟨hQ, hQ'⟩ := hb.payment hm hy hyi (show 0 ≤ 2 * A / B by positivity) i
  let δ := A * (F.p.δ + F.q.δ)
  have hc : Integrable (fun _ : Ω ↦ δ) μ := integrable_const _
  refine ⟨fun ω ↦ U ω + (4 * A / B * ‖a ω‖ ^ 2 - i * ⟪a ω, (s ω).u - F.xs⟫) +
    (2 * A / B * ‖b ω‖ ^ 2 - i * ⟪b ω, (s ω).v - F.ys⟫) + δ,
    ⟨((hu.1.fun_add hP).fun_add hQ).add hc, ?_⟩, ?_⟩
  · filter_upwards [hu.2, steps] with ω hω st
    obtain ⟨h, ξ, r, d, hs⟩ := st
    apply (hs.augmented_le hB hA hi hAi hi2).trans
    unfold δ
    simp only [div_eq_mul_inv]
    linarith only [hω]
  · rw [integral_add ((hu.1.fun_add hP).fun_add hQ) hc, integral_add (hu.1.fun_add hP) hQ,
      integral_add hu.1 hP, integral_const, probReal_univ, one_smul]
    unfold δ
    simp only [div_eq_mul_inv] at hP' hQ' ⊢
    linarith only [hP', hQ']

private theorem Run.telescoped (run : Run F μ B vp vq z k) (hB : 0 < B) (j : ℕ) (hj : j ≤ k) :
    ∃ U, Covers F μ B (mass j) (z j) U ∧
      (∫ ω, U ω ∂μ) ≤ B * (∫ ω, errorSq F (z 0 ω) ∂μ) +
        ((j : ℝ) + 2) / 3 * mass j * ((4 * vp + 2 * vq) / B + F.p.δ + F.q.δ) := by
  induction j with
  | zero =>
    refine ⟨fun ω ↦ B * errorSq F (z 0 ω), ⟨run.init.const_mul B, ?_⟩, ?_⟩
    · filter_upwards [run.start] with ω hω
      simp only [mass, Nat.cast_zero, zero_mul, zero_div, augmented, energy, errorSq,
        hω.1, hω.2, zero_add, add_zero]
      linarith only [mul_nonneg hB.le (sq_nonneg ‖(z 0 ω).b - F.xs‖)]
    · simp [integral_const_mul, mass]
  | succ j ih =>
    obtain ⟨U, hU, hint⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨m, a, b, hm, hx, hy, ha, hb, hs⟩ := run.steps j hj
    let : MeasurableSpace Ω := mΩ
    have hdiff : mass (j + 1) - (j + 1 : ℝ) = mass j := by
      simp only [mass, Nat.cast_succ]
      ring
    have hA : 0 < mass (j + 1) := by simp only [mass, Nat.cast_succ]; positivity
    have hAi : 0 ≤ mass (j + 1) - (j + 1 : ℝ) := by rw [hdiff]; unfold mass; positivity
    have hi2 : (j + 1 : ℝ) ^ 2 ≤ 2 * mass (j + 1) := by
      simp only [mass, Nat.cast_succ]
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    rw [← hdiff] at hU
    obtain ⟨V, hV, hnext⟩ := hU.advance hB hA (by positivity) hAi hi2 hm hx hy ha hb hs
    refine ⟨V, hV, hnext.trans ?_⟩
    apply (add_le_add_left hint _).trans
    simp only [mass, Nat.cast_succ]
    exact le_of_eq (by ring)

/-- Stronger asymmetric version of Lemma 5.3 with a coefficient of two for
the second variance. The starting distribution need not be deterministic. -/
theorem Run.asymmetric (run : Run F μ B vp vq z k) (hB : 0 < B)
    (hk : 4 * Real.sqrt B ≤ (k : ℝ)) :
    Integrable (fun ω ↦ errorSq F (z k ω)) μ ∧
    (∫ ω, errorSq F (z k ω) ∂μ) ≤ 1 / 4 * (∫ ω, errorSq F (z 0 ω) ∂μ) +
      2 * ((k : ℝ) + 2) / 3 * ((4 * vp + 2 * vq) / B + F.p.δ + F.q.δ) := by
  have hmass : 8 * B ≤ mass k := by
    have hsq := pow_le_pow_left₀ (by positivity) hk 2
    rw [mul_pow, Real.sq_sqrt hB.le] at hsq
    unfold mass
    linarith only [hsq, Nat.cast_nonneg (α := ℝ) k]
  have hm : 0 < mass k := lt_of_lt_of_le (by positivity) hmass
  obtain ⟨U, hU, hint⟩ := run.telescoped hB k le_rfl
  have hctrl := (hU.controls hB hm.le).mono fun _ h ↦ h.1
  have hout := majorized (show 0 < mass k / 2 by positivity) hU.1 run.output
    (fun ω ↦ by unfold errorSq; positivity) hctrl
  refine ⟨hout, ?_⟩
  have bound := (integral_mono_ae (hout.const_mul (mass k / 2)) hU.1 hctrl).trans hint
  rw [integral_const_mul] at bound
  have hnn : 0 ≤ ∫ ω, errorSq F (z 0 ω) ∂μ :=
    integral_nonneg fun ω ↦ by unfold errorSq; positivity
  apply le_of_mul_le_mul_left _ hm
  linarith only [bound, mul_le_mul_of_nonneg_right hmass hnn]

/-- Lemma 5.3. Symmetric form, valid without changing constants after exchange
of the players. The conclusion includes square integrability for restarting. -/
theorem Run.contraction (run : Run F μ B vp vq z k) (hB : 0 < B)
    (hk : 4 * Real.sqrt B ≤ (k : ℝ)) :
    Integrable (fun ω ↦ errorSq F (z k ω)) μ ∧
    (∫ ω, errorSq F (z k ω) ∂μ) ≤ 1 / 4 * (∫ ω, errorSq F (z 0 ω) ∂μ) +
      2 * ((k : ℝ) + 2) / 3 * ((4 * vp + 4 * vq) / B + F.p.δ + F.q.δ) := by
  obtain ⟨hout, hb⟩ := run.asymmetric hB hk
  have hk' : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  obtain ⟨_, _, b, _, _, _, _, hq, _⟩ := run.steps 0 (by exact_mod_cast hk')
  let : MeasurableSpace Ω := mΩ
  have hv : 0 ≤ vq :=
    le_trans (integral_nonneg (f := fun ω ↦ ‖b ω‖ ^ 2) (fun _ ↦ sq_nonneg _)) hq.variance
  refine ⟨hout, hb.trans ?_⟩
  gcongr
  norm_num

end Saddle.Noisy
