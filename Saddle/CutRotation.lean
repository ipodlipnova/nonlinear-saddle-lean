import Saddle.Family
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace
variable {d m k : ℕ} {a b c η H A : ℝ}
open Saddle.Resisting Saddle.Oracle Saddle.Simulation Saddle.Chain

theorem include_inner (hd : m+1 ≤ d) (v : V (m+1)) (x : V d) :
    ⟪writePart 1 v,x⟫ = ⟪v,readPart m 1 x⟫ := by
  let f := Fin.castLE hd
  rw [PiLp.inner_apply,PiLp.inner_apply]
  have he : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin d ↦ z.val) h)
  let g := fun i : Fin d ↦ ⟪writePart 1 v i,x i⟫
  have hh : ∑ i ∈ univ.image f, g i = ∑ i, g i := by
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    have hu : ¬ i.val < m+1 := fun ht ↦ hi (mem_image.mpr ⟨⟨i.val,ht⟩,mem_univ _,rfl⟩)
    have hz : writePart 1 v i = 0 := dif_neg (show ¬i.val < m+1 from hu)
    simp only [g,hz,inner_zero_left]
  rw [sum_image he.injOn] at hh
  rw [← hh]
  refine sum_congr rfl fun i _ ↦ ?_
  have hw : writePart 1 v (f i) = v i := dif_pos (show (f i).val < m+1 from i.isLt)
  have hr : readPart m 1 x i = x (f i) := dif_pos (i.isLt.trans_le hd)
  simp only [g,hw,hr]

def includeBlock (hd : m+1 ≤ d) : V (m+1) →ₗᵢ[ℝ] V d where
  toFun := writePart 1
  map_add' u v := by
    ext i
    simp only [writePart,WithLp.ofLp_toLp,PiLp.add_apply]
    split <;> simp
  map_smul' t v := by
    ext i
    simp only [writePart,WithLp.ofLp_toLp,PiLp.smul_apply,RingHom.id_apply]
    split <;> simp
  norm_map' v := by
    have hr : readPart m (1 : Perm d) (writePart 1 v) = v :=
      congrArg (fun z : Pt (m+1) ↦ z.fst) (read_write hd (1,1) (pair v 0))
    have h := include_inner hd v (writePart (1 : Perm d) v)
    rw [hr,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def transposeBlock (U : V (m+1) →ₗᵢ[ℝ] V d) :=
  ContinuousLinearMap.adjoint U.toContinuousLinearMap

theorem dimension (U : V (m+1) →ₗᵢ[ℝ] V d) : m+1 ≤ d := by
  have h := LinearMap.finrank_le_finrank_of_injective (f := U.toLinearMap) U.injective
  simpa [V] using h

/-- A single change of orthonormal coordinates carries both the embedding
and its adjoint. This works for arbitrary isometries, not just coordinate subsets. -/
theorem extendBlock (U : V (m+1) →ₗᵢ[ℝ] V d) :
    ∃ R : V d ≃ₗᵢ[ℝ] V d, (∀ v, R (writePart 1 v) = U v) ∧
      ∀ x, readPart m 1 (R.symm x) = transposeBlock U x := by
  let hd := dimension U
  let E := includeBlock hd
  let K := U.comp E.equivRange.symm.toLinearIsometry
  let R := K.extend.toLinearIsometryEquiv rfl
  have he (v : V (m+1)) : R (writePart 1 v) = U v := by
    change K.extend (E.equivRange v : V d) = U v
    rw [K.extend_apply]
    exact congrArg U (E.equivRange.symm_apply_apply v)
  refine ⟨R,he,?_⟩
  intro x
  apply ext_inner_left ℝ
  intro v
  rw [← include_inner hd,← R.inner_map_eq_flip,he]
  exact (ContinuousLinearMap.adjoint_inner_right U.toContinuousLinearMap v x).symm

end Saddle.Hard.Sample

