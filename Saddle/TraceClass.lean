import Saddle.TraceUpper
import Mathlib.Analysis.Calculus.ContDiff.Basic
noncomputable section
namespace Saddle.Oracle
open Filter Asymptotics Saddle.Normalization
open scoped RealInnerProductSpace Topology

variable {X Y E : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup E]

theorem blocks_continuous {g : X → Y → E} {L M : ℝ}
    (h : ∀ x y u v, ‖g x y - g u v‖ ≤ L*‖x-u‖ + M*‖y-v‖) :
    Continuous (fun z : X × Y ↦ g z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun t : X × Y ↦ h t.1 t.2 z.1 z.2)
  have hc : Continuous (fun t : X × Y ↦ L * ‖t.1-z.1‖ + M * ‖t.2-z.2‖) := by fun_prop
  simpa using hc.tendsto z

theorem single_continuous {g : X → E} {L : ℝ}
    (h : ∀ x u, ‖g x - g u‖ ≤ L*‖x-u‖) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ h t z)
  have hc : Continuous (fun t ↦ L * ‖t-z‖) := by fun_prop
  simpa using hc.tendsto z

variable [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y]

/-- Joint differentiability from the two section models and the mixed bound.
The product here has the max norm. -/
theorem joint_C1 {F : X → Y → ℝ} {g : X → Y → X} {k : X → Y → Y}
    {L M H μ ν : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M) (hh : 0 ≤ H) (hu : 0 ≤ μ) (hv : 0 ≤ ν)
    (hx : ∀ y, Models (fun x ↦ F x y) (fun x ↦ g x y) μ L)
    (hy : ∀ x, Models (fun y ↦ -F x y) (k x) ν M)
    (hg : ∀ x y u v, ‖g x y - g u v‖ ≤ L*‖x-u‖ + H*‖y-v‖)
    (hk : ∀ x y u v, ‖k x y - k u v‖ ≤ H*‖x-u‖ + M*‖y-v‖) :
    ContDiff ℝ 1 (fun z : X × Y ↦ F z.1 z.2) := by
  let D := fun z : X × Y ↦ ((innerSL ℝ (g z.1 z.2)).comp (ContinuousLinearMap.fst ℝ X Y)) -
    ((innerSL ℝ (k z.1 z.2)).comp (ContinuousLinearMap.snd ℝ X Y))
  have hd : Continuous D := by
    exact (((innerSL ℝ).continuous.comp (blocks_continuous hg)).clm_comp continuous_const).sub
      (((innerSL ℝ).continuous.comp (blocks_continuous hk)).clm_comp continuous_const)
  have hD (z : X × Y) : HasFDerivAt (fun z : X × Y ↦ F z.1 z.2) (D z) z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hsmall : (fun a : X × Y ↦ ‖a‖^2) =o[𝓝 0] fun a ↦ a :=
      ((isLittleO_pow_id (𝕜 := ℝ) (by decide : 1 < 2)).comp_tendsto
        (show Tendsto (fun a : X × Y ↦ ‖a‖) (𝓝 0) (𝓝 0) by
          simpa using (continuous_norm.tendsto (0 : X × Y)))).of_norm_right
    apply IsBigO.trans_isLittleO _ hsmall
    apply isBigO_of_le' (c := L/2 + M/2 + H)
    intro a
    change ‖F (z.1+a.1) (z.2+a.2) - F z.1 z.2 -
      (⟪g z.1 z.2,a.1⟫ - ⟪k z.1 z.2,a.2⟫)‖ ≤ _
    have h1 := hx (z.2+a.2) z.1 (z.1+a.1)
    have h2 := hy z.1 z.2 (z.2+a.2)
    simp only [add_sub_cancel_left] at h1 h2
    have h3 := hg z.1 (z.2+a.2) z.1 z.2
    rw [sub_self,norm_zero,mul_zero,zero_add,add_sub_cancel_left] at h3
    have h4 := (norm_inner_le_norm (𝕜 := ℝ) (g z.1 (z.2+a.2)-g z.1 z.2) a.1).trans
      ((mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (norm_snd_le a) hh)
          (norm_fst_le a) (norm_nonneg _) (by positivity)))
    rw [Real.norm_eq_abs,inner_sub_left,abs_le] at h4
    have h5 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le a) 2) (div_nonneg hl (by norm_num : (0:ℝ) ≤ 2))
    have h6 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le a) 2) (div_nonneg hm (by norm_num : (0:ℝ) ≤ 2))
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _),abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h4.1,h4.2,h5,h6,
      mul_nonneg (div_nonneg hu (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖a.1‖),mul_nonneg (div_nonneg hv (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖a.2‖),
      mul_nonneg (div_nonneg hl (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖a‖),mul_nonneg (div_nonneg hm (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖a‖)]
  rw [contDiff_one_iff_fderiv]
  exact ⟨fun z ↦ (hD z).differentiableAt,(show fderiv ℝ (fun z : X × Y ↦ F z.1 z.2) = D
    from funext fun z ↦ (hD z).fderiv).symm ▸ hd⟩

variable [CompleteSpace X] [CompleteSpace Y]

theorem Full.joint_C1 {B : Shape} (w : Full X Y B) :
    ContDiff ℝ 1 (fun z : X × Y ↦ w.F z.1 z.2) :=
  Oracle.joint_C1 (B.hx.le.trans B.hLx) (B.hy.le.trans B.hLy) B.hxy B.hx.le B.hy.le
    w.modelX w.modelY w.lip_x w.lip_y

theorem Instance.joint_C1 {A : Params} (w : Instance X Y A) :
    ContDiff ℝ 1 (fun z : X × Y ↦ w.G z.1 z.2) :=
  Oracle.joint_C1 A.hxx A.hyy A.hxy le_rfl le_rfl w.modelX w.modelY w.lip_x w.lip_y

theorem function_C1 [CompleteSpace E] [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E}
    {L : ℝ} (hg : ∀ x, HasGradientAt f (g x) x)
    (h : ∀ x u, ‖g x-g u‖ ≤ L * ‖x-u‖) : ContDiff ℝ 1 f := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x ↦ (hg x).hasFDerivAt.differentiableAt,?_⟩
  have he : fderiv ℝ f = fun x ↦ innerSL ℝ (g x) := funext fun x ↦ (hg x).hasFDerivAt.fderiv
  rw [he]
  exact (innerSL ℝ).continuous.comp (single_continuous h)
end Saddle.Oracle
