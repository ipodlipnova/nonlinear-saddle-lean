import Saddle.HolderSegment
import Saddle.Normalization
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Rescaling of Hölder remainders and sampled gradients
-/
noncomputable section
namespace Saddle.Holder

open Saddle.Normalization Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : E → ℝ} {s : E → E} {v H μ : ℝ}

/-- Under the same coordinate change as the exact coupling, the normalized
subgradients have precisely the bound used in Section 5. -/
theorem Data.rescale (d : Data p s v H) (hμ : 0 < μ) :
    Data (fun x ↦ p (unscale μ x)) (fun x ↦ (1 / √μ) • s (unscale μ x))
      v (H / μ ^ ((1 + v) / 2)) := by
  refine ⟨?_, ?_, d.vn, d.vu, div_nonneg d.hn (by positivity)⟩
  · intro x y
    have h := d.lower (unscale μ x) (unscale μ y)
    unfold unscale at *
    rw [← smul_sub, real_inner_smul_right] at h
    rw [real_inner_smul_left]
    exact h
  intro x y _
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have he := d.all_bound (unscale μ x) (unscale μ y)
  rw [unscale_dist, Real.mul_rpow (by positivity) (norm_nonneg _)] at he
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ 1 / √μ by positivity)).trans_eq ?_
  have hscale : 1 / √μ * (1 / √μ) ^ v = 1 / μ ^ ((1 + v) / 2) := by
    rw [← Real.rpow_one_add' (by positivity) (by have := d.vn; positivity),
      Real.div_rpow (by positivity) (by positivity), Real.one_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hμ.le, show 1 / 2 * (1 + v) = (1 + v) / 2 by ring]
  calc
    _ = H * (1 / √μ * (1 / √μ) ^ v) * ‖x - y‖ ^ v := by ring
    _ = _ := by rw [hscale]; ring

/-- Normalization of each squared noise sample, before conditional averaging. -/
theorem sample_rescale (hμ : 0 < μ) (a b : E) :
    ‖(1 / √μ) • a - (1 / √μ) • b‖ ^ 2 = ‖a - b‖ ^ 2 / μ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
    Real.sq_sqrt hμ.le]
  ring

/-- Continuity of the value function follows also at exponent zero. -/
theorem Data.continuous (d : Data p s v H) : Continuous p := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  let L (y : E) := p x + ⟪s x, y - x⟫
  let U (y : E) := L y + H / (1 + v) * ‖y - x‖ ^ (1 + v)
  have hv : 0 < 1 + v := by have := d.vn; positivity
  have cl : Continuous L := by unfold L; fun_prop
  have cu : Continuous U := cl.add (continuous_const.mul
    ((Real.continuous_rpow_const hv.le).comp (continuous_id.sub continuous_const).norm))
  have hl : L x = p x := by simp [L]
  have hu : U x = p x := by simp [U, hl, Real.zero_rpow hv.ne']
  have tl := cl.continuousAt (x := x)
  have tu := cu.continuousAt (x := x)
  unfold ContinuousAt at *
  rw [hl] at tl
  rw [hu] at tu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tl tu (d.lower x) (d.segment x)

end Saddle.Holder
