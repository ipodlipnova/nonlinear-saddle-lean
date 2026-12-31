import Saddle.Cap

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H s : ℝ} {J : Pt d → ℝ}

def scaledPay (s : ℝ) (J : Pt d → ℝ) (z : Pt d) := s * J z

theorem smooth_scale (hj : ∀ n : ℕ, ContDiff ℝ n J) (n : ℕ) :
    ContDiff ℝ n (scaledPay s J) := contDiff_const.mul (hj n)

theorem hess_scale (hj : ∀ n : ℕ, ContDiff ℝ n J) (s : ℝ) (z u v : Pt d) :
    Hess (scaledPay s J) z u v = s*Hess J z u v := by
  have hh := smooth_scale (s:=s) hj 2
  have he (w) : Hess (scaledPay s J) z w w = s * Hess J z w w :=
    ((hess_jet hh z w).unique ((hess_jet (hj 2) z w).scale s)).2
  have hp := polar hh z u v
  rw [he,he] at hp
  linarith only [hp,congrArg (s*·) (polar (hj 2) z u v)]

theorem precise_restore (hj : ∀ n : ℕ, ContDiff ℝ n J)
    (hd : 0 < δ) (hu : δ ≤ 1/2) (hc : δ ≤ c)
    (h : Control M 0 0 (2*c) δ (fun z ↦ J z - baseline z)) :
    CurvatureOK (1+2*δ) (1+2*δ) (3*c) (scaledPay (2-δ)⁻¹ J) := by
  let G := fun z ↦ J z - baseline z
  have he (z v : Pt d) : Hess G z v v = Hess J z v v - Hess baseline z v v :=
    ((hess_jet h.sm z v).unique ((hess_jet (hj 2) z v).sub (hess_jet sm_base z v))).2
  have hw (z u v : Pt d) : Hess G z u v = Hess J z u v - Hess baseline z u v := by
    have hh := polar h.sm z u v
    change Hess G z _ _ - Hess G z _ _ = 4*Hess G z u v at hh
    rw [he,he] at hh
    linarith only [hh,polar (hj 2) z u v,polar sm_base z u v]
  change Control _ _ _ _ _ G at h
  have hp : 0 < 2-δ := by linarith
  have htop : 2+δ ≤ (2-δ)*(1+2*δ) := by nlinarith
  refine ⟨smooth_scale hj,?_,?_,?_⟩
  · intro z v
    have hh := h.xx z (X v) rfl
    rw [he,xnorm,(base_blocks z v 0).1] at hh
    rw [hess_scale hj,le_inv_mul_iff₀ hp, inv_mul_le_iff₀ hp]
    constructor <;> linarith only [hh,mul_le_mul_of_nonneg_right htop (sq_nonneg ‖v‖)]
  · intro z v
    have hh := h.yy z (Y v) rfl
    rw [he,ynorm,(base_blocks z 0 v).2.1] at hh
    rw [hess_scale hj,← mul_neg,le_inv_mul_iff₀ hp, inv_mul_le_iff₀ hp]
    constructor <;> linarith only [hh,mul_le_mul_of_nonneg_right htop (sq_nonneg ‖v‖)]
  · intro z u v
    have hh := h.xy z (X u) (Y v) rfl rfl
    rw [hw,xnorm,ynorm,(base_blocks z u v).2.2,sub_zero] at hh
    rw [hess_scale hj,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,← mul_assoc,← mul_assoc]
    have hn : 0 ≤ c := hd.le.trans hc
    exact hh.trans (by gcongr;nlinarith)

end Sample
end Saddle.Hard
