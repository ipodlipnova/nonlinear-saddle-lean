import Saddle.Remaining

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


open Saddle.Hard.Axis

def reach (A : Params) : Prop :=
  A.Lxy ≤ √((A.μx+A.Lxx)*(A.μy+A.Lyy)) ∨
    max (max (1+A.Lxx/A.μx) (1+A.Lyy/A.μy)) (A.Lxy/√(A.μx*A.μy)) < 4

theorem reach_iff (A : Params) : reach A ↔ covered (combined A) := by
  simp only [covered,combined,large,scaleD,xval,yval,zval,reach,add_div,
    div_self A.hx.ne',div_self A.hy.ne',not_le]

theorem G_reduction {A : Params} {K : ℝ} (hK : 0 < K) (he : 0 < ε) (hu : ε ≤ 1/2)
    (h : Required (combined A) ε (Full.complexity (combined A)*multiplier (combined A) ε/K)) :
    RequiredG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/(4*K)) := by
  let B := combined A
  have hc : couplingCost B ≤ 4*Full.complexity B := by
    have hh := (Comparison.equivalent (sub_nonneg.mpr ((one_le_div B.hx).mpr B.hLx))
      (sub_nonneg.mpr ((one_le_div B.hy).mpr B.hLy)) (div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy)))).2
    rwa [add_sub_cancel,add_sub_cancel] at hh
  have hf : 0 ≤ multiplier B ε := zero_le_one.trans (factor_bounds _ _ _ he hu).1
  apply Required.transfer
  apply h.reduce
  rw [← (Axis.transfer A ε).1,← (Axis.transfer A ε).2,div_le_div_iff₀ (by positivity) hK]
  change couplingCost B * multiplier B ε*K ≤ Full.complexity B*multiplier B ε*(4*K)
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hf hK.le)]

theorem random_G : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    reach A →
    RequiredG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/L) := by
  obtain ⟨K,hK,h⟩ := certified
  exact ⟨4*K,by positivity,fun A ε he hu hc ↦
    G_reduction hK he hu (h _ _ he hu ((reach_iff A).mp hc))⟩

theorem joint_G_reduction {A : Params} {K : ℝ} (hK : 0 < K) (he : 0 < ε) (hu : ε ≤ 1/2)
    (h : JointRequired (combined A) ε (Full.complexity (combined A)*multiplier (combined A) ε/K)) :
    JointRequiredG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/(4*K)) := by
  let B := combined A
  have hc : couplingCost B ≤ 4*Full.complexity B := by
    have hh := (Comparison.equivalent (sub_nonneg.mpr ((one_le_div B.hx).mpr B.hLx))
      (sub_nonneg.mpr ((one_le_div B.hy).mpr B.hLy)) (div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy)))).2
    rwa [add_sub_cancel,add_sub_cancel] at hh
  have hf : 0 ≤ multiplier B ε := zero_le_one.trans (factor_bounds _ _ _ he hu).1
  apply JointRequired.transfer
  apply h.reduce
  rw [← (Axis.transfer A ε).1,← (Axis.transfer A ε).2,div_le_div_iff₀ (by positivity) hK]
  change couplingCost B * multiplier B ε*K ≤ Full.complexity B*multiplier B ε*(4*K)
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hf hK.le)]

theorem conditional_G (hyp : TightCase) : ∃ L : ℝ, 0 < L ∧
    ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    JointRequiredG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/L) := by
  obtain ⟨K,hK,h⟩ := conditional_completion hyp
  exact ⟨4*K,by positivity,fun A ε he hu ↦ joint_G_reduction hK he hu (h _ _ he hu)⟩
end Sample
end Saddle.Hard
