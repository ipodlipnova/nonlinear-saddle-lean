import Saddle.SkewLaw

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Saddle.Hard.Axis
variable {B : Shape}

theorem strong_slack (hx : B.μx < B.Lx) (hy : B.μy < B.Ly)
    (hz : 2 ≤ zval B) (he : 0 < ε) (hu : ε ≤ 1/2) :
    FinitePrice B ε (zval B * log (1/ε) / 768) := by
  have ha : 1 < xval B := (one_lt_div B.hx).mpr hx
  have hb : 1 < yval B := (one_lt_div B.hy).mpr hy
  let δ := min (1/2) (min ((xval B-1)/2) ((yval B-1)/2))
  have hd : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have ht : δ ≤ 1/2 := min_le_left _ _
  have hxy : 1+2*δ ≤ xval B ∧ 1+2*δ ≤ yval B := by
    obtain ⟨hl,hr⟩ := le_min_iff.mp
      (show δ ≤ min ((xval B-1)/2) ((yval B-1)/2) from min_le_right _ _)
    constructor <;> linarith
  obtain ⟨d,⟨D⟩⟩ := small_slack hd ht (show δ ≤ zval B/3 by linarith) he hu
  have hw := D.transport (B:=B) hxy.1 hxy.2 (show 3*(zval B/3) ≤ zval B by linarith)
    (by linarith)
  refine ⟨_,d,?_,⟨hw⟩⟩
  linarith only [Quadratic.bilinear_budget (show 0 < zval B/3 by linarith) he hu]

def region (B : Shape) := covered B ∨ (B.μx < B.Lx ∧ B.μy < B.Ly)

theorem interior_law : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    region B → FinitePrice B ε (Full.complexity B * multiplier B ε / L) := by
  obtain ⟨K,hK,h⟩ := finite_base
  let L := K+3072
  have hL : 0 < L := by unfold L;linarith
  refine ⟨L,hL,?_⟩
  intro B ε he hu hreg
  have hf : 1 ≤ multiplier B ε := (factor_bounds _ _ _ he hu).1
  have hn := mul_nonneg (show 0 ≤ Full.complexity B from sqrt_nonneg _) (zero_le_one.trans hf)
  by_cases hc : covered B
  · exact (h B ε he hu hc).lower (div_le_div_of_nonneg_left hn hK (by unfold L;linarith))
  obtain ⟨hz,hb,hs⟩ := strong_only B hc
  obtain ⟨hx,hy⟩ := hreg.resolve_left hc
  apply (strong_slack hx hy hz he hu).lower
  have he' : multiplier B ε = 2*log (1/ε) := if_pos hs
  rw [he',div_le_div_iff₀ hL (by norm_num : (0:ℝ) < 768)]
  have hpos : 0 ≤ log (1/ε) := by linarith [log_half he hu]
  unfold L
  linarith only [mul_le_mul_of_nonneg_right hb hpos,
    show 0 ≤ zval B*log (1/ε)*K from mul_nonneg (mul_nonneg (by linarith) hpos) hK.le]

theorem random_full_interior : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    region B → Required B ε (Full.complexity B * multiplier B ε / L) := by
  obtain ⟨L,hL,h⟩ := interior_law
  exact ⟨L,hL,fun B ε he hu hc ↦ (h B ε he hu hc).required he⟩

theorem random_G_interior : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (reach A ∨ (0 < A.Lxx ∧ 0 < A.Lyy)) →
    RequiredG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/L) := by
  obtain ⟨K,hK,h⟩ := random_full_interior
  refine ⟨4*K,by positivity,?_⟩
  intro A ε he hu hc
  apply G_reduction hK he hu
  apply h _ _ he hu
  exact hc.imp (reach_iff A).mp (fun h ↦ ⟨lt_add_of_pos_right _ h.1,lt_add_of_pos_right _ h.2⟩)

theorem boundary (h : ¬ region B) :
    (B.Lx = B.μx ∨ B.Ly = B.μy) ∧ √(B.Lx * B.Ly) < B.Lxy ∧
    2 ≤ zval B ∧ Full.complexity B ≤ 2*zval B ∧ large B := by
  obtain ⟨hc,hn⟩ := not_or.mp h
  refine ⟨?_,lt_of_not_ge (not_or.mp hc).1,strong_only B hc⟩
  by_cases hx : B.μx < B.Lx
  · exact Or.inr (le_antisymm (not_lt.mp (fun hy ↦ hn ⟨hx,hy⟩)) B.hLy)
  exact Or.inl (le_antisymm (not_lt.mp hx) B.hLx)
end Sample
end Saddle.Hard
