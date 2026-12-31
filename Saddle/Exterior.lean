import Saddle.Accumulation

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

variable {f : Pt (m+1) → ℝ} {a₁ a₂ : ℝ}

theorem cutoff_outer (h : Caps a₁ a₂) (hh : 1 ≤ H) (ha : 0 < A) (z v : Pt d) :
    let φ := fun x : Pt d ↦ cutoff A H (‖x‖^2)
    |Ds φ z v| * (H*‖z‖) ≤ a₁*‖v‖ ∧ |Hess φ z v v| * (H*‖z‖^2) ≤ (a₁+a₂)*‖v‖^2 := by
  intro φ
  have hp : C2 φ := (cutoff_smooth ha (by linarith : 0 < H)).comp (contDiff_id.norm_sq ℝ)
  obtain ⟨s,t,hj,hs,ht⟩ := radial h hh ha z v
  obtain ⟨rfl,rfl⟩ := (hess_jet hp z v).unique hj
  exact ⟨hs,ht⟩

theorem read_zero (u : World d) : readAt m u 0 = 0 := by
  apply same_pair <;> apply PiLp.ext <;> intro i <;> simp [readAt,pair,readPart]

theorem outside_step {α : ℝ} (hα : 0 ≤ α) (hr : Rates M a b c) (h : Caps a₁ a₂) (hh : 1 ≤ H)
    (hd : 0 ≤ δ) (hu : δ ≤ 1) (hb : (12*a₁+4*a₂)*(M+1) ≤ α*H)
    (hf : Control M a b c δ f) (hs : f 0 = 0) (ha : ‖fderiv ℝ f 0‖ < A)
    (hm : m+1 ≤ d) (u : World d) :
    Control M a b c (δ+α) (fun z ↦ cutoff A H (‖z‖^2)*f (readAt m u z)) := by
  let g := f ∘ readAt m u
  have hp := (norm_nonneg _).trans_lt ha
  have hg : Control M a b c δ g := hf.pull hr hd (selected hm u)
  have hz : Control M a b c δ (fun _ : Pt d ↦ 0) := Control.zero hr hd
  let φ := fun x : Pt d ↦ cutoff A H (‖x‖^2)
  have hφ : C2 φ := (cutoff_smooth hp (by linarith : 0 < H)).comp (contDiff_id.norm_sq ℝ)
  have hw : (fun z : Pt d ↦ cutoff A H (‖z‖^2)*f (readAt m u z)) =
      blend (fun _ ↦ 0) g φ := by funext z;simp [blend,g,φ]
  rw [hw]
  have hw' : C2 (blend (fun _ ↦ 0) g φ) := hz.sm.add (hφ.mul (hg.sm.sub hz.sm))
  apply combine hz hg hw'
  intro z
  by_cases hb' : ‖z‖ < A
  · have he : blend (fun _ ↦ 0) g φ =ᶠ[𝓝 z] g := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hb')] with y hy
      have hy' : ‖y‖ ≤ A := le_of_lt hy
      simp only [blend,φ,inside hp (by linarith : 0 < H)
        (pow_le_pow_left₀ (norm_nonneg y) hy' 2),sub_zero,one_mul,zero_add]
    refine ⟨1,zero_le_one,le_rfl,?_⟩
    intro v w
    rw [Hess,(he.fderiv (𝕜:=ℝ)).fderiv_eq,sub_self,zero_mul,zero_add,one_mul,Hess,sub_self,abs_zero]
    positivity
  have hM : 0 ≤ M+1 := by linarith [hr.m]
  refine ⟨φ z,(cut_range _ _ _).1,(cut_range _ _ _).2,
    blend_close hz.sm hg.sm hφ h hh hM hα hb ?_⟩
  intro v
  obtain ⟨h1,h2⟩ := cutoff_outer h hh hp z v
  have h0 : g 0 = 0 := by simp [g,read_zero,hs]
  have hder (w) : |Ds g 0 w - Ds (fun _ : Pt d ↦ 0) 0 w| ≤ (M+1)*‖z-0‖*‖w‖ := by
    have hu' : Ds g 0 w = Ds f (readAt m u 0) (readAt m u w) := pull_D (selected hm u) hf.sm _ _
    rw [hu',read_zero,sub_zero]
    have he0 : Ds (fun _ : Pt d ↦ 0) 0 w = 0 := by simp [Ds]
    rw [he0,sub_zero,← Real.norm_eq_abs,Ds]
    refine ((fderiv ℝ f 0).le_opNorm _).trans ?_
    have hmy : ‖fderiv ℝ f 0‖ ≤ (M+1)*‖z‖ := by
      nlinarith [hr.m,norm_nonneg z]
    exact mul_le_mul hmy ((selected hm u).norm _) (norm_nonneg _) (by positivity)
  have hx := flat_gap hz.sm hg.sm
    (fun x v' w ↦ (hz.glob x v' w).trans (by gcongr))
    (fun x v' w ↦ (hg.glob x v' w).trans (by gcongr)) hM z 0 h0 hder v
  rw [sub_zero z] at hx
  exact ⟨_,norm_nonneg _,h1,h2,hx⟩

theorem accumulated_precise {α : ℝ} (hr : Rates M a b c) (h : Caps a₁ a₂)
    (hh : 1 ≤ H) (ha : 0 < η) (hp : 0 < α) (ht : m*α + α ≤ 1)
    (hb : (12*a₁+4*a₂)*(M+1) ≤ α*H)
    (hf : Control M a b c 0 f) (hs : Flat f) (h0 : f 0 = 0)
    (hc : ‖fderiv ℝ (stage (cutoff η H) f m) 0‖ < A) (hm : m+1 ≤ d) (u : World d) :
    Control M a b c (m*α+α) (fun z ↦ localize A H η f u z - baseline z) := by
  have hi := stages hr h hh ha hp ht hb hf hs m le_rfl
  have hq := outside_step hp.le hr h hh (by positivity) (by linarith) hb hi
    ((stage_origin _ _ _).trans h0) hc hm u
  simpa only [localize,add_sub_cancel_left] using hq

theorem accumulated (hr : Rates M a b c) (h : Caps a₁ a₂) (hh : 1 ≤ H) (ha : 0 < η)
    (hb : (12*a₁+4*a₂)*(M+1) ≤ allowance m*H)
    (hf : Control M a b c 0 f) (hs : Flat f) (h0 : f 0 = 0)
    (hc : ‖fderiv ℝ (stage (cutoff η H) f m) 0‖ < A) (hm : m+1 ≤ d) (u : World d) :
    Control M a b c (1/2) (fun z ↦ localize A H η f u z - baseline z) := by
  have hs' := accumulated_precise hr h hh ha (allowance_pos m) (by rw [allowance_sum];norm_num)
    hb hf hs h0 hc hm u
  rwa [allowance_sum] at hs'

end Sample
end Saddle.Hard
