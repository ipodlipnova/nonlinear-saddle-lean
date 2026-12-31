import Saddle.Uniform
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! From gradient and strong convexity hypotheses to two-sided models,
including both exact curvature endpoints. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Normalization Set Filter
open scoped RealInnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {μ L : ℝ} {f : X → ℝ} {g : X → X}

theorem line_derivative (hg : ∀ x, HasGradientAt f (g x) x) (x v : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪g (x + t • v), v⟫ t := by
  have hd : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (hg _).hasFDerivAt.comp_hasDerivAt t hd

theorem lower_model (hg : ∀ x, HasGradientAt f (g x) x)
    (hc : StrongConvexOn univ μ f) (x y : X) :
    f x + ⟪g x, y-x⟫ + μ/2 * ‖y-x‖^2 ≤ f y := by
  have hl := (line_derivative hg x (y-x) 0).tendsto_slope_zero_right
  have hu : Tendsto (fun t : ℝ ↦ f y - f x - (1-t)*(μ/2*‖y-x‖^2)) (𝓝[>] 0)
      (𝓝 (f y - f x - (1-0)*(μ/2*‖y-x‖^2))) :=
    (show Continuous (fun t : ℝ ↦ f y - f x - (1-t)*(μ/2*‖y-x‖^2)) by fun_prop)
      |>.continuousAt |>.continuousWithinAt
  have he : ⟪g (x + (0:ℝ) • (y-x)), y-x⟫ ≤ f y - f x - (1-0)*(μ/2*‖y-x‖^2) := by
    apply le_of_tendsto_of_tendsto hl hu
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
    change 0 < t at ht
    change t < 1 at ht'
    have h := hc.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht'.le) ht.le (by ring)
    rw [show (1-t) • x + t • y = x + t • (y-x) by module, norm_sub_rev] at h
    simp only [smul_eq_mul] at h
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [inv_mul_le_iff₀ ht]
    linarith only [h]
  simp only [zero_smul,add_zero] at he
  linarith only [he]

theorem upper_model (hg : ∀ x, HasGradientAt f (g x) x)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L*‖x-y‖) (x y : X) :
    f y ≤ f x + ⟪g x, y-x⟫ + L/2*‖y-x‖^2 := by
  let v := y-x
  let F := fun t : ℝ ↦ f (x + t • v) - (L/2*‖v‖^2)*t^2
  let d := fun t : ℝ ↦ ⟪g (x+t • v),v⟫ - L*‖v‖^2*t
  have hd (t : ℝ) : HasDerivAt F (d t) t := by
    have h := (line_derivative hg x v t).sub
      (((hasDerivAt_id' t).pow 2).const_mul (L/2*‖v‖^2))
    unfold F d
    have h' : HasDerivAt F (⟪g (x+t • v),v⟫ -
        L/2*‖v‖^2 * ((↑(2:ℕ):ℝ)*t^(2-1:ℕ)*1)) t := h
    norm_num at h'
    rw [show L*‖v‖^2*t = L/2*‖v‖^2*(2*t) by ring]
    exact h'
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F d zero_lt_one
    (continuous_iff_continuousAt.mpr (fun z ↦ (hd z).continuousAt) |>.continuousOn)
    (fun z _ ↦ hd z)
  have hc := hl (x+t • v) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hc
  have hp := (le_abs_self _).trans ((abs_real_inner_le_norm (g (x+t • v)-g x) v).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg v)))
  rw [inner_sub_left] at hp
  have hv : x + v = y := by unfold v; abel
  simp only [d,F,sub_zero,div_one,one_smul,hv,one_pow,mul_one,zero_smul,add_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at he
  change f y ≤ f x + ⟪g x,v⟫ + L/2*‖v‖^2
  linarith only [he,hp]

theorem first_order (hg : ∀ x, HasGradientAt f (g x) x)
    (hc : StrongConvexOn univ μ f) (hl : ∀ x y, ‖g x - g y‖ ≤ L*‖x-y‖) :
    Models f g μ L :=
  fun x y ↦ ⟨lower_model hg hc x y, upper_model hg hl x y⟩

end Saddle.Oracle
