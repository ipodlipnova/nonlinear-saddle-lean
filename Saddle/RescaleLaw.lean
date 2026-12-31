import Saddle.FineRadii

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H s : ℝ} {J : Pt d → ℝ}

theorem gradient_scale (hj : ∀ n : ℕ, ContDiff ℝ n J) (s : ℝ) (z : Pt d) :
    gradient (scaledPay s J) z = s • gradient J z := by
  apply ext_inner_right ℝ
  intro v
  have hh := smooth_scale (s:=s) hj 2
  have eq := ((hess_jet hh z v).unique ((hess_jet (hj 2) z v).scale s)).1
  rw [real_inner_smul_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  rw [directional hh,directional (hj 2)] at eq
  exact eq

theorem saddle_scale (hs : 0 < s) {z : Pt d} (hj : localSaddle J z) :
    localSaddle (scaledPay s J) z := by
  constructor
  · filter_upwards [hj.1] with x hx
    exact mul_le_mul_of_nonneg_left hx hs.le
  · filter_upwards [hj.2] with y hy
    change -(s*J _) ≤ -(s*J _)
    rw [← mul_neg,← mul_neg]
    exact mul_le_mul_of_nonneg_left hy hs.le

def scaleRecord (s : ℝ) (l : History (V d)) : History (V d) :=
  l.map fun u ↦ (u.1,s*u.2.1,s • u.2.2)

theorem scale_answer (hj : ∀ n : ℕ, ContDiff ℝ n J) (s : ℝ) (z : Pt d) :
    answer (scaledPay s J) z = (s*(answer J z).1,s • (answer J z).2) := by
  simp only [answer,gradient_scale hj]
  refine Prod.ext rfl (same_pair rfl ?_)
  change -(s • (gradient J z).snd) = s • -(gradient J z).snd
  rw [smul_neg]

theorem scale_record {F : World d → Pt d → ℝ} (hf : ∀ u, ∀ n : ℕ, ContDiff ℝ n (F u))
    (s : ℝ) (ask : History (V d) → Pt d) (u : World d) (t : ℕ) :
    run (fun _ v ↦ answer (scaledPay s (F v))) ask u t =
    scaleRecord s (run (fun _ v ↦ answer (F v)) (ask ∘ scaleRecord s) u t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,scale_answer (hf u),run]
    rfl
end Sample
end Saddle.Hard
