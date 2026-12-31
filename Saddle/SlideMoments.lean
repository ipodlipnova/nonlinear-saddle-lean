import Saddle.SlideStep

/-!
# Second moments of the iterates and the centered payment

The upper and lower models alone imply a linear growth estimate on the selected
subgradient. Thus no moment hypothesis on intermediate states is needed.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open scoped RealInnerProductSpace
open MeasureTheory
variable {X Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Pair.growth (p : Pair X) (x : X) :
    ‖p.g x - p.g 0‖^2 ≤ 4 * (1+p.L) * (p.L * ‖x‖^2 + p.d) := by
  let z := p.g x - p.g 0
  let a := (2 * (1+p.L))⁻¹
  have hl := p.hL
  have ha : 0 < a := by unfold a; positivity
  have h1 := p.upper (x+a • z) 0
  have h2 := p.lower x 0
  have h3 := p.lower (x+a • z) x
  have h4 : ‖x+a • z‖^2 ≤ 2*‖x‖^2 + 2*a^2*‖z‖^2 := by
    have h := sq_nonneg ‖x-a • z‖
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h
    linarith
  have he : ‖z‖^2 = ⟪p.g x,z⟫ - ⟪p.g 0,z⟫ := by
    rw [← inner_sub_left]
    exact (real_inner_self_eq_norm_sq z).symm
  simp only [sub_zero, add_sub_cancel_left, inner_add_right, real_inner_smul_right] at h1 h2 h3
  have hh : a * ‖z‖^2 ≤ p.L * ‖x‖^2 + p.L * a^2 * ‖z‖^2 + p.d := by
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h4 hl, congrArg (a * ·) he]
  have hid : 2 * a * (1+p.L) = 1 := by unfold a; field_simp
  have hb : (a/2) * ‖z‖^2 ≤ p.L * ‖x‖^2 + p.d := by
    linarith only [hh, congrArg (· * (a*‖z‖^2)) hid, mul_nonneg (sq_nonneg a) (sq_nonneg ‖z‖)]
  change ‖z‖^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+p.L by positivity),
    congrArg (· * ‖z‖^2) hid]

theorem Pair.g_mem (p : Pair X) {x : Ω → X} (hx : MemLp x 2 μ)
    (hg : AEStronglyMeasurable (fun ω ↦ p.g (x ω)) μ) :
    MemLp (fun ω ↦ p.g (x ω)) 2 μ := by
  have hdiff : MemLp (fun ω ↦ p.g (x ω) - p.g 0) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hg.sub aestronglyMeasurable_const)).mpr
    have hh := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
    refine (((hh.const_mul p.L).add (integrable_const p.d)).const_mul (4 * (1+p.L))).mono_nonneg
      ((hg.sub aestronglyMeasurable_const).norm.pow 2) (ae_of_all _ fun _ ↦ sq_nonneg _) ?_
    exact ae_of_all _ fun ω ↦ p.growth (x ω)
  simpa only [Pi.add_def, sub_add_cancel] using hdiff.add (memLp_const (p.g 0))

theorem Pair.q_mem (p : Pair X) {x : Ω → X} (hx : MemLp x 2 μ) :
    MemLp (fun ω ↦ p.Q (x ω)) 2 μ := by
  have hq : LipschitzWith ⟨p.M,p.hm⟩ p.Q := lipschitzWith_iff_norm_sub_le.mpr p.lip
  have h := hq.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable
  have hdiff : MemLp (fun ω ↦ p.Q (x ω) - p.Q 0) 2 μ := by
    refine (hx.norm.const_smul p.M).mono' (h.sub aestronglyMeasurable_const) ?_
    exact ae_of_all _ fun ω ↦ by simpa only [sub_zero,Pi.smul_apply,smul_eq_mul] using p.lip (x ω) 0
  simpa only [Pi.add_def, sub_add_cancel] using hdiff.add (memLp_const (p.Q 0))

variable [CompleteSpace X]

def payment (p : Pair X) (s : ℝ) (u x e : X) : ℝ :=
  p.d + ‖e‖^2 / (2*p.τ) + s * ⟪e,u-x⟫

omit [IsProbabilityMeasure μ] [CompleteSpace X] in
theorem Pair.quiet (p : Pair X) {e : Ω → X}
    (hn : Noisy.Noise μ m e p.V) : ∀ᵐ ω ∂μ, p.τ = 0 → e ω = 0 := by
  by_cases ht : p.τ = 0
  · have hs := (memLp_two_iff_integrable_sq_norm hn.sq.aestronglyMeasurable).mp hn.sq
    have hu := hn.variance.trans_eq (p.silent ht)
    have hl := integral_nonneg (μ := μ) (f := fun ω ↦ ‖e ω‖^2) (fun _ ↦ sq_nonneg _)
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hs).mp (hu.antisymm hl)
    filter_upwards [hz] with ω h
    intro _
    simpa using h
  · exact ae_of_all _ fun _ he ↦ (ht he).elim

theorem Pair.payment_mean (p : Pair X) (s : ℝ) (u : X)
    {e x : Ω → X}
    (hn : Noisy.Noise μ m e p.V) (hm : m ≤ mΩ)
    (hx : AEStronglyMeasurable[m] x μ) (hi : MemLp x 2 μ) :
    Integrable (fun ω ↦ payment p s u (x ω) (e ω)) μ ∧
    (∫ ω, payment p s u (x ω) (e ω) ∂μ) ≤ p.d + p.V / (2*p.τ) := by
  have hh : MemLp (fun ω ↦ u - x ω) 2 μ := (memLp_const u).sub hi
  have hh' : AEStronglyMeasurable[m] (fun ω ↦ u - x ω) μ :=
    aestronglyMeasurable_const.sub hx
  obtain ⟨hit,hzero⟩ := hn.test hm hh' ((memLp_two_iff_integrable_sq_norm
    hh.aestronglyMeasurable).mp hh)
  have he := (memLp_two_iff_integrable_sq_norm hn.sq.aestronglyMeasurable).mp hn.sq
  have hp : Integrable (fun ω ↦ p.d + ‖e ω‖^2 / (2*p.τ)) μ :=
    (integrable_const p.d).add (he.div_const (2*p.τ))
  refine ⟨hp.add (hit.const_mul s), ?_⟩
  unfold payment
  rw [integral_add hp (hit.const_mul s), integral_const_mul, hzero, mul_zero, add_zero,
    integral_add (integrable_const _) (he.div_const _), integral_const, probReal_univ,
    one_smul, integral_div]
  exact add_le_add_right (div_le_div_of_nonneg_right hn.variance
    (mul_nonneg (by norm_num) p.ht)) _

end Saddle.Stochastic.Sliding
