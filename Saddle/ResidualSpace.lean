import Saddle.Reveal

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Finset Submodule
variable {v : Fin d → V n} {u w : V n}
def prepend (u : V n) (v : Fin d → V n) : Fin (d+1) → V n := Fin.cons u v

theorem ortho_more (h : Orthonormal ℝ v) (hu : ‖u‖ = 1) (hv : ∀ i, ⟪v i,u⟫ = 0) :
    Orthonormal ℝ (prepend u v) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [prepend,hu,hv,orthonormal_iff_ite.mp h]
  rw [real_inner_comm,hv,if_neg (Ne.symm (Fin.succ_ne_zero _))]

def parallel (v : Fin d → V n) (u : V n) := ∑ i, ⟪v i,u⟫ • v i
def rest (v : Fin d → V n) (u : V n) := u - parallel v u
def residual (v : Fin d → V n) (w u : V n) :=
  rest v u - (⟪rest v w,rest v u⟫/‖rest v w‖^2) • rest v w

theorem rest_zero (h : Orthonormal ℝ v) (u : V n) (i : Fin d) : ⟪v i,rest v u⟫ = 0 := by
  simp [rest,parallel,inner_sub_right,inner_sum,real_inner_smul_right,
    orthonormal_iff_ite.mp h]

theorem residual_old (h : Orthonormal ℝ v) (w u : V n) (i : Fin d) :
    ⟪v i,residual v w u⟫ = 0 := by
  simp [residual,inner_sub_right,real_inner_smul_right,rest_zero h]

theorem residual_extra (h : Orthonormal ℝ v) (w u : V n) : ⟪w,residual v w u⟫ = 0 := by
  have hh : ⟪parallel v w,residual v w u⟫ = 0 := by
    simp [parallel,sum_inner,real_inner_smul_left,residual_old h]
  have he : ⟪rest v w,residual v w u⟫ = 0 := by
    by_cases hz : rest v w = 0
    · rw [hz,inner_zero_left]
    rw [residual,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)),sub_self]
  rwa [rest,inner_sub_left,hh,sub_zero] at he

theorem parallel_mem (v : Fin d → V n) (w u : V n) :
    parallel v u ∈ span ℝ (Set.range (prepend w v)) := by
  apply Submodule.sum_mem;intro i _
  exact Submodule.smul_mem _ _ (subset_span ⟨i.succ,by simp [prepend]⟩)

theorem degenerate {u w : V n} {v : Fin d → V n} (h : residual v w u = 0) :
    u ∈ span ℝ (Set.range (prepend w v)) := by
  let W := span ℝ (Set.range (prepend w v))
  have hw : w ∈ W := subset_span ⟨0,by simp [prepend]⟩
  have hh : rest v w ∈ W := W.sub_mem hw (parallel_mem v w w)
  have he : rest v u ∈ W := by
    rw [sub_eq_zero.mp h]
    exact W.smul_mem _ hh
  simpa only [rest,sub_add_cancel] using W.add_mem he (parallel_mem v w u)

theorem outside (hd : d+1 < n) (v : Fin d → V n) (w : V n) :
    ∃ i : Fin n, residual v w ((EuclideanSpace.basisFun (Fin n) ℝ) i) ≠ 0 := by
  classical
  by_contra! h
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let S := Set.range (prepend w v)
  have he : (⊤ : Submodule ℝ (V n)) ≤ span ℝ S := by
    rw [← b.toBasis.span_eq]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩;exact degenerate (h i)
  have hh := (Submodule.finrank_mono he).trans (finrank_span_le_card (R:=ℝ) S)
  have hn : S.toFinset.card ≤ d+1 := by
    rw [Set.toFinset_card]
    simpa [S] using Fintype.card_range_le (prepend w v)
  have hh' := hh.trans hn
  simp only [finrank_top,finrank_euclideanSpace_fin] at hh'
  omega
end Saddle.Hard.Rotation
