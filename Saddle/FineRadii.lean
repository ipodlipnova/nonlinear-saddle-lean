import Saddle.Slack

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H s : ℝ} {J : Pt d → ℝ}

theorem precise_radii {F : V (m+1) → V (m+1) → ℝ} {U V' : V (m+1) → V (m+1) → V (m+1)}
    (hf : Good 1 1 c F U V') (hd : 0 < δ) (hu : δ ≤ 1/2) (hc : δ ≤ c)
    (hs : Flat (residual F)) (p : Pt (m+1)) :
    ∃ H, 0 < H ∧ ∀ η, 0 < η → ∃ A, ‖p‖ < A ∧
      ∀ d, m+1 ≤ d → ∀ u : World d,
      CurvatureOK (1+2*δ) (1+2*δ) (3*c)
        (scaledPay (2-δ)⁻¹ (localize A H η (residual F) u)) := by
  obtain ⟨s,t,hs'⟩ := finite_caps
  let M := ceiling 1 1 c
  let α := δ/((m:ℝ)+1)
  have he : m*α + α = δ := by unfold α;field_simp
  have hp : 0 < α := by unfold α;positivity
  let H := max 1 ((12*s+4*t)*(M+1)/α)
  have hh : 1 ≤ H := le_max_left _ _
  have hH : (12*s+4*t)*(M+1) ≤ α*H := by
    rw [mul_comm (α),← div_le_iff₀ hp];exact le_max_right _ _
  have hr : Rates M 0 0 (2*c) :=
    ⟨by unfold M ceiling;linarith,by linarith,by linarith,by linarith⟩
  refine ⟨H,by linarith,?_⟩
  intro η hη
  let R := ‖fderiv ℝ (stage (cutoff η H) (residual F) m) 0‖
  let A := ‖p‖+R+1
  have hp' : ‖p‖ < A := by unfold A R;linarith [norm_nonneg (fderiv ℝ (stage (cutoff η H) (residual F) m) 0)]
  have hv : R < A := by unfold A;linarith [norm_nonneg p]
  refine ⟨A,hp',?_⟩
  intro d hm u
  have ha' : 0 < A := (norm_nonneg _).trans_lt hp'
  have hi : Control M 0 0 (2*c) 0 (residual F) := by
    simpa only [mul_one,sub_self] using initial hf le_rfl le_rfl (hd.le.trans hc)
  apply precise_restore (fun n ↦ sm_embedded ha' (by linarith) hη (res_sm hf n) u) hd hu hc
  have hx := accumulated_precise hr hs' hh hη hp (by rw [he];linarith) hH hi hs
      (by simp [residual,fn,baseline]) hv hm u
  rwa [he] at hx
end Sample
end Saddle.Hard
