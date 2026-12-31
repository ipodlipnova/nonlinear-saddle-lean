import Saddle.ZeroSupport

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

/-- Bounds for the residual over the baseline. The diagonal endpoints include
zero, so the discarded directions stay admissible under a projection. -/
structure Control (M a b c δ : ℝ) (f : Pt d → ℝ) : Prop where
  sm : C2 f
  glob : ∀ z u v, |Hess f z u v| ≤ (M+δ)*‖u‖*‖v‖
  xx : ∀ z v, v.snd = 0 →
    -(δ*‖v‖^2) ≤ Hess f z v v ∧ Hess f z v v ≤ (a+δ)*‖v‖^2
  yy : ∀ z v, v.fst = 0 →
    -(δ*‖v‖^2) ≤ -Hess f z v v ∧ -Hess f z v v ≤ (b+δ)*‖v‖^2
  xy : ∀ z u v, u.snd = 0 → v.fst = 0 → |Hess f z u v| ≤ (c+δ)*‖u‖*‖v‖

structure Rates (M a b c : ℝ) : Prop where
  m : 0 ≤ M
  x : 0 ≤ a
  y : 0 ≤ b
  z : 0 ≤ c

variable {f g w : Pt d → ℝ} {e : ℕ} {t α : ℝ}
theorem Control.pull (h : Control M a b c δ f) (hr : Rates M a b c) (hd : 0 ≤ δ)
    (P : BlockMap e d) : Control M a b c δ (f ∘ P.f) := by
  have ha := hr.x
  have hb := hr.y
  have hc := hr.z
  have hm := hr.m
  refine ⟨h.sm.comp P.smooth,?_,?_,?_,?_⟩
  · intro z u v
    rw [pull_H P h.sm]
    exact (h.glob _ _ _).trans (by gcongr <;> apply P.norm)
  · intro z v hv
    rw [pull_H P h.sm]
    obtain ⟨hl,hu⟩ := h.xx _ _ (P.left _ hv)
    exact ⟨le_trans (by gcongr;apply P.norm) hl,hu.trans (by gcongr;apply P.norm)⟩
  · intro z v hv
    rw [pull_H P h.sm]
    obtain ⟨hl,hu⟩ := h.yy _ _ (P.right _ hv)
    exact ⟨le_trans (by gcongr;apply P.norm) hl,hu.trans (by gcongr;apply P.norm)⟩
  · intro z u v hu hv
    rw [pull_H P h.sm]
    exact (h.xy _ _ _ (P.left _ hu) (P.right _ hv)).trans (by gcongr <;> apply P.norm)

theorem Control.zero (hr : Rates M a b c) (hd : 0 ≤ δ) :
    Control M a b c δ (fun _ : Pt d ↦ 0) := by
  have ha := hr.x
  have hb := hr.y
  have hc := hr.z
  have hm := hr.m
  have he (z u v : Pt d) : Hess (fun _ ↦ 0) z u v = 0 := by
    simp [Hess,show fderiv ℝ (fun _ : Pt d ↦ (0:ℝ)) = fun _ ↦ 0 from funext (fun _ ↦ by simp)]
  refine ⟨contDiff_const,?_,?_,?_,?_⟩
  all_goals intros;rw [he];simp only [abs_zero,neg_zero,neg_nonpos]; first | positivity | constructor <;> positivity

theorem interval {x y w l r s : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : l ≤ x ∧ x ≤ r)
    (hy : l ≤ y ∧ y ≤ r) (hw : |w-((1-t)*x+t*y)| ≤ s) :
    l-s ≤ w ∧ w ≤ r+s := by
  constructor
  · linarith only [(abs_le.mp hw).1,mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hy.1 ht]
  · linarith only [(abs_le.mp hw).2,mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hy.2 ht]

theorem combine (hf : Control M a b c δ f) (hg : Control M a b c δ g)
    (hw : C2 w) (h : ∀ z, ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ NearForm f g w z t α) :
    Control M a b c (δ+α) w := by
  refine ⟨hw,?_,?_,?_,?_⟩
  · intro z u v
    obtain ⟨t,ht,ht',hn⟩ := h z
    have hh := interval ht ht' (abs_le.mp (hf.glob z u v)) (abs_le.mp (hg.glob z u v)) (hn u v)
    rw [abs_le];constructor <;> linarith only [hh]
  · intro z v hv
    obtain ⟨t,ht,ht',hn⟩ := h z
    have hh := interval ht ht' (hf.xx z v hv) (hg.xx z v hv) (hn v v)
    constructor <;> linarith only [hh]
  · intro z v hv
    obtain ⟨t,ht,ht',hn⟩ := h z
    have hh := interval ht ht' (hf.yy z v hv) (hg.yy z v hv) (w := -Hess w z v v)
      (s := α*‖v‖*‖v‖) (by rw [abs_le];constructor <;> linarith only [abs_le.mp (hn v v)])
    constructor <;> linarith only [hh]
  · intro z u v hu hv
    obtain ⟨t,ht,ht',hn⟩ := h z
    have hh := interval ht ht' (abs_le.mp (hf.xy z u v hu hv))
      (abs_le.mp (hg.xy z u v hu hv)) (hn u v)
    rw [abs_le];constructor <;> linarith only [hh]

theorem cut_range (A H t : ℝ) : 0 ≤ cutoff A H t ∧ cutoff A H t ≤ 1 := by
  unfold cutoff;split
  · norm_num
  · exact ⟨sub_nonneg.mpr (smoothTransition.le_one _),sub_le_self _ (smoothTransition.nonneg _)⟩

end Sample
end Saddle.Hard
