import Saddle.SlidePrice
import Saddle.SlideExpectation

/-!
# Stochastic sliding bound for a fixed comparator

The deterministic radius R bounds the initial expected squared norm. There is
no bounded domain restriction or requirement that the comparator be a solution.
The list can contain any number of active function/operator pairs.
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
variable {X Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem Pair.continuous (p : Pair X) : Continuous p.f := by
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  let U := fun x : X ↦ Real.sqrt (4 * (1+p.L) * (p.L * ‖x‖^2 + p.d)) + ‖p.g 0‖
  have hc : Continuous U := by unfold U; fun_prop
  have h1 : Continuous (fun x ↦ p.f u + ⟪p.g u,x-u⟫) := by fun_prop
  have h2 : Continuous (fun x ↦ p.f u + U x * ‖x-u‖) := by fun_prop
  have t1 : Tendsto (fun x ↦ p.f u + ⟪p.g u,x-u⟫) (𝓝 u) (𝓝 (p.f u)) := by
    simpa using h1.tendsto u
  have t2 : Tendsto (fun x ↦ p.f u + U x * ‖x-u‖) (𝓝 u) (𝓝 (p.f u)) := by
    simpa using h2.tendsto u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t1 t2 (fun x ↦ p.lower x u) (fun x ↦ ?_)
  have hu : ‖p.g x‖ ≤ U x := (norm_le_norm_sub_add _ _).trans
    (add_le_add_left (Real.le_sqrt_of_sq_le (p.growth x)) _)
  have he := (neg_le_abs _).trans ((abs_real_inner_le_norm (p.g x) (u-x)).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
  rw [norm_sub_rev] at he
  change p.f x ≤ p.f u + U x * ‖x-u‖
  linarith only [p.lower u x,he]

theorem Pair.f_int (p : Pair X) {y : Ω → X} (hy : MemLp y 2 μ) :
    Integrable (fun ω ↦ p.f (y ω)) μ := by
  have h1 := (hy.norm.integrable (by norm_num)).const_mul ‖p.g 0‖
  have h2 := ((memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp hy).const_mul (p.L/2)
  refine ((((integrable_const |p.f 0|).add h1).add h2).add (integrable_const p.d)).mono'
    (p.continuous.comp_aestronglyMeasurable hy.aestronglyMeasurable) ?_
  refine ae_of_all _ fun ω ↦ ?_
  change ‖p.f (y ω)‖ ≤ |p.f 0| + ‖p.g 0‖ * ‖y ω‖ + p.L/2 * ‖y ω‖^2 + p.d
  have hl := p.lower (y ω) 0
  have hu := p.upper (y ω) 0
  rw [sub_zero] at hl hu
  rw [Real.norm_eq_abs]
  have hq := abs_le.mp (abs_real_inner_le_norm (p.g 0) (y ω))
  exact abs_le.mpr ⟨by linarith [neg_le_abs (p.f 0),p.hd,mul_nonneg p.hL (sq_nonneg ‖y ω‖)],
    by linarith [le_abs_self (p.f 0)]⟩

def weakGap (ps : List (Pair X)) (u y : X) :=
  funcs ps y - funcs ps u + ⟪ops ps u,y-u⟫

theorem weak_integrable (ps : List (Pair X)) (u : X) {y : Ω → X} (hy : MemLp y 2 μ) :
    Integrable (fun ω ↦ weakGap ps u (y ω)) μ := by
  have hf : Integrable (fun ω ↦ funcs ps (y ω)) μ := by
    induction ps with
    | nil => exact integrable_const _
    | cons p ps ih => exact (p.f_int hy).add ih
  have hx : MemLp (fun ω ↦ y ω - u) 2 μ := hy.sub (memLp_const u)
  refine (hf.sub (integrable_const _)).add ?_
  exact ((hx.norm.integrable (by norm_num)).const_mul ‖ops ps u‖).mono'
    (aestronglyMeasurable_const.inner hx.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

def Run (μ : Measure Ω) (ps : List (Pair X)) (x y : Ω → X) : Prop :=
  ∃ D, Exec μ ps (horizon ps) 1 1 0 0 0 (fun ω _ ↦ x ω) D y

variable [CompleteSpace X]

/-- Equation (95) for stochastic recursive sliding in full space. -/
theorem Run.rate {ps : List (Pair X)} {x y : Ω → X} (run : Run μ ps x y)
    (u : X) (hx : MemLp x 2 μ) {R : ℝ} (hR : (∫ ω, ‖x ω-u‖^2 ∂μ) ≤ R) :
    MemLp y 2 μ ∧ Integrable (fun ω ↦ weakGap ps u (y ω)) μ ∧
    (∫ ω, weakGap ps u (y ω) ∂μ) ≤ series 0 1 R ps := by
  obtain ⟨D,h⟩ := run
  have hy := (h.moments MemLp.zero MemLp.zero (fun _ ↦ hx)).2
  have hy' := weak_integrable ps u hy
  obtain ⟨U,hU,hU',cu⟩ := h.certificate u one_pos one_pos le_rfl (by norm_num)
    MemLp.zero MemLp.zero (fun _ ↦ hx)
  rw [progress_horizon,one_mul] at hU'
  have hdiff : MemLp (fun ω ↦ x ω - u) 2 μ := hx.sub (memLp_const u)
  have hi := (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  have hnn := (integral_nonneg (μ := μ) (f := fun ω ↦ ‖x ω-u‖^2) (fun _ ↦ sq_nonneg _)).trans hR
  have hc := price ps (i := 0) (A := 1) one_pos le_rfl (by norm_num) hnn
  rw [one_pow, div_one, one_mul] at hc
  refine ⟨hy, hy', le_trans ?_ hc⟩
  have hi' := hi.const_mul (exposure ps 1)
  refine le_trans (integral_mono_ae hy' (hi'.add hU) ?_) ?_
  · filter_upwards [cu] with ω hw
    simp only [cert,progress_horizon,one_mul,one_pow,stored_initial,gap,pref,Pi.zero_apply,
      one_smul,zero_smul,add_zero,zero_add,aff] at hw
    change weakGap ps u (y ω) ≤ exposure ps 1 * ‖x ω-u‖^2 + U ω
    unfold weakGap
    linarith only [hw,stored_nn ps one_pos (D ω) u]
  · simp only [Pi.add_apply, integral_add hi' hU, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hR (exposure_nn ps one_pos)) hU'

end Saddle.Stochastic.Sliding
