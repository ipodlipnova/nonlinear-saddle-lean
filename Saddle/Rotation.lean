import Saddle.HistoryObjectives
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
abbrev Rot (n : ℕ) := V n ≃ₗᵢ[ℝ] V n
def op (r : Rot n) : V n →L[ℝ] V n := r.toContinuousLinearEquiv.toContinuousLinearMap
scoped instance (n : ℕ) : TopologicalSpace (Rot n) := TopologicalSpace.induced op inferInstance
scoped instance (n : ℕ) : MeasurableSpace (Rot n) := borel (Rot n)
scoped instance (n : ℕ) : BorelSpace (Rot n) := ⟨rfl⟩
scoped instance (n : ℕ) : MeasurableSpace (V n) := borel (V n)
scoped instance (n : ℕ) : BorelSpace (V n) := ⟨rfl⟩

theorem emb : IsEmbedding (op (n:=n)) := by
  refine ⟨⟨rfl⟩,?_⟩
  intro r s h
  apply LinearIsometryEquiv.ext;intro x
  exact DFunLike.congr_fun h x

scoped instance (n : ℕ) : T2Space (Rot n) := emb.t2Space
scoped instance (n : ℕ) : SecondCountableTopology (Rot n) := emb.secondCountableTopology

theorem op_closed : IsClosed (Set.range (op (n:=n))) := by
  have he : Set.range (op (n:=n)) = ⋂ x : V n, {f : V n →L[ℝ] V n | ‖f x‖ = ‖x‖} := by
    ext f
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨r,rfl⟩ x;exact r.norm_map x
    · intro h
      let g : V n →ₗᵢ[ℝ] V n := ⟨f.toLinearMap,h⟩
      exact ⟨g.toLinearIsometryEquiv rfl,rfl⟩
  rw [he];exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const

scoped instance (n : ℕ) : CompactSpace (Rot n) := by
  constructor
  rw [emb.isCompact_iff,Set.image_univ]
  apply (isCompact_closedBall (0 : V n →L[ℝ] V n) 1).of_isClosed_subset op_closed
  rintro _ ⟨r,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (op r).opNorm_le_bound zero_le_one fun x ↦ by rw [one_mul];exact (r.norm_map x).le

theorem app_mul (r s : Rot n) (x : V n) : (r*s) x = r (s x) := rfl
theorem app_one (x : V n) : (1:Rot n) x = x := rfl
theorem invapp (r : Rot n) (x : V n) : r⁻¹ (r x) = x := r.symm_apply_apply _
theorem appinv (r : Rot n) (x : V n) : r (r⁻¹ x) = x := r.apply_symm_apply _

scoped instance (n : ℕ) : IsTopologicalGroup (Rot n) where
  continuous_mul := by
    rw [emb.continuous_iff]
    exact (emb.continuous.comp continuous_fst).clm_comp (emb.continuous.comp continuous_snd)
  continuous_inv := by
    rw [emb.continuous_iff]
    have h : op ∘ (Inv.inv : Rot n → Rot n) = fun r ↦ ContinuousLinearMap.adjoint (op r) := by
      funext r
      apply ContinuousLinearMap.ext
      intro x
      apply ext_inner_right ℝ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (r.symm.inner_map_eq_flip x y)
    rw [h];exact ContinuousLinearMap.adjoint.continuous.comp emb.continuous

theorem eval_cont : Continuous (fun z : Rot n × V n ↦ z.1 z.2) :=
  (emb.continuous.comp continuous_fst).clm_apply continuous_snd

theorem act {f : X → Rot n} {v : X → V n} (hf : Measurable f) (hv : Measurable v) :
    Measurable (fun x ↦ f x (v x)) := eval_cont.measurable.comp (hf.prodMk hv)
end Saddle.Hard.Rotation
