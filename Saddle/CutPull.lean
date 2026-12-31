import Saddle.CutRotation
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace ContDiff
open Saddle.Resisting Saddle.Oracle Saddle.Simulation Saddle.Chain
variable {d m k i j : ℕ} {a b c η H A : ℝ}

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem sub_gradient (I : X →ₗᵢ[ℝ] V d) {f : V d → ℝ} {u : V d} {x : X}
    (hf : HasGradientAt f u (I x)) :
    HasGradientAt (fun v ↦ f (I v)) (ContinuousLinearMap.adjoint I.toContinuousLinearMap u) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  convert! hf.comp x I.toContinuousLinearMap.hasFDerivAt using 1
  ext v
  exact ContinuousLinearMap.adjoint_inner_left I.toContinuousLinearMap v u

omit [CompleteSpace X] in
theorem sub_strong (I : X →ₗᵢ[ℝ] V d) {f : V d → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) :
    StrongConvexOn Set.univ μ (fun x ↦ f (I x)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ s t hs ht h
  have he := hf.2 (Set.mem_univ (I x)) (Set.mem_univ (I y)) hs ht h
  simpa only [map_add,map_smul,← map_sub,I.norm_map] using he

theorem sub_bound (I : X →ₗᵢ[ℝ] V d) (x y : V d) :
    let T := ContinuousLinearMap.adjoint I.toContinuousLinearMap
    ‖T x - T y‖ ≤ ‖x - y‖ := by
  intro T
  rw [← map_sub]
  have h : ‖T‖ ≤ 1 := by
    unfold T
    rw [LinearIsometryEquiv.norm_map]
    exact I.norm_toContinuousLinearMap_le
  exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
    (one_mul _).le)

/-- Pulling a full oracle back to two different subspaces keeps all five parameters. -/
def subFull {B : Shape} (w : Full (V d) (V d) B) (I : X →ₗᵢ[ℝ] V d)
    (J : Y →ₗᵢ[ℝ] V d) : Full X Y B where
  F x y := w.F (I x) (J y)
  gx x y := ContinuousLinearMap.adjoint I.toContinuousLinearMap (w.gx (I x) (J y))
  gy x y := ContinuousLinearMap.adjoint J.toContinuousLinearMap (w.gy (I x) (J y))
  grad_x _ _ := sub_gradient I (w.grad_x _ _)
  grad_y _ _ := sub_gradient J (w.grad_y _ _)
  sc_x _ := sub_strong I (w.sc_x _)
  sc_y _ := sub_strong J (w.sc_y _)
  lip_x x y u v := by
    apply (sub_bound I _ _).trans
    simpa only [← map_sub,I.norm_map,J.norm_map] using w.lip_x (I x) (J y) (I u) (J v)
  lip_y x y u v := by
    apply (sub_bound J _ _).trans
    simpa only [← map_sub,I.norm_map,J.norm_map] using w.lip_y (I x) (J y) (I u) (J v)

theorem sub_center {B : Shape} {w : Full (V d) (V d) B} (I : X →ₗᵢ[ℝ] V d)
    (J : Y →ₗᵢ[ℝ] V d) (x : X) (y : Y)
    (hr : StrictAt B.params w.F (pair (I x) (J y))) :
    StrictAt B.params (subFull w I J).F (pair x y) := by
  intro u v
  have hs := hr (I u) (J v)
  rw [show (pair (I x) (J y)).fst = I x from rfl,
    show (pair (I x) (J y)).snd = J y from rfl,← map_sub,← map_sub,I.norm_map,J.norm_map] at hs
  exact hs

end Saddle.Hard.Sample
