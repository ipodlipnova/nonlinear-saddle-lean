import Saddle.Moving

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

open Submodule
def mirror (x : V n) : Rot n := (ℝ ∙ x)ᗮ.reflection
theorem mirror_apply (x y : V n) :
    mirror x y = y - (2/‖x‖^2 * ⟪x,y⟫) • x := by
  rw [mirror,reflection_orthogonal_apply,reflection_singleton_apply,neg_sub,two_smul,
    ← add_smul,RCLike.ofReal_real_eq_id,id]
  congr 2;ring

theorem mirror_send {x y : V n} (h : ‖x‖ = ‖y‖) : mirror (x-y) x = y :=
  reflection_sub h

theorem mirror_mem {x y : V n} (h : ⟪x,y⟫ = 0) : mirror x y = y := by
  simp [mirror_apply,h]

theorem mirror_cov (r : Rot n) (x y : V n) :
    mirror (r x) (r y) = r (mirror x y) := by
  rw [mirror_apply,mirror_apply,r.norm_map,r.inner_map_map,map_sub,map_smul]

theorem mirror_meas : Measurable (mirror (n:=n)) := by
  rw [← (emb.measurableEmbedding op_closed.measurableSet).measurable_comp_iff]
  let R := fun x : V n ↦ (ContinuousLinearMap.smulRightL ℝ (V n) (V n))
    ((InnerProductSpace.toDual ℝ (V n)) x) x
  have hc : Continuous R :=
    ((ContinuousLinearMap.smulRightL ℝ (V n) (V n)).continuous.comp
      (InnerProductSpace.toDual ℝ (V n)).continuous).clm_apply continuous_id
  have he : op ∘ (mirror (n:=n)) = fun x ↦ ContinuousLinearMap.id ℝ (V n) -
      (2/‖x‖^2 : ℝ) • R x := by
    funext x
    apply ContinuousLinearMap.ext;intro y
    change mirror x y = y - (2/‖x‖^2 : ℝ) • (⟪x,y⟫ • x)
    rw [mirror_apply,mul_smul]
  rw [he]
  exact measurable_const.sub ((measurable_const.div (measurable_id.norm.pow_const 2)).smul hc.measurable)

theorem mirror_fixed (r : Rot n) (x y : V n) (hy : r y = y) :
    mirror (r x - x) y = y := by
  apply mirror_mem
  rw [inner_sub_left,sub_eq_zero]
  exact (congrArg (fun z ↦ ⟪r x,z⟫) hy.symm).trans (r.inner_map_map x y)

end Saddle.Hard.Rotation
