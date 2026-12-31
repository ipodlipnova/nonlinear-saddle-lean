import Saddle.PaperLocal
import Saddle.CutPaper

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature Saddle.Resisting Saddle.Oracle Saddle.Hard.Sample
open scoped Topology RealInnerProductSpace ContDiff

/-- Lemma 6.1 for the same endpoint function used by the local block. -/
theorem paper_hidden :
    ContDiff ℝ ∞ Phi ∧ BoundedHessian Phi ∧
    (∀ a b u v, Phi (a,b,u,v) = -Phi (b,a,v,u)) ∧
    (∀ a b, HasDerivAt (fun u ↦ Phi (a,b,u,0)) 0 0 ∧
      HasDerivAt (fun v ↦ Phi (a,b,0,v)) 0 0) ∧
    (∀ a b : ℝ, 4 ≤ a → 4 ≤ b →
      ∀ᶠ z : Quad in 𝓝 (a,b,a,b), Phi z = z.1*z.2.2.2 - z.2.2.1*z.2.1) ∧
    (∀ᶠ z : Quad in 𝓝 0, Phi z = 0) :=
  ⟨contDiff_infty.mpr coupling_smooth,Phi_bound,coupling_skew,
    fun a b ↦ ⟨coupling_dx a b,coupling_dy a b⟩,
    fun _ _ ha hb ↦ coupling_near_diagonal ha hb,coupling_near_origin⟩

/-- Proposition 7.1 in the full class, with the exact center and both support
properties, including the empty prefix (k=0). -/
theorem paper_chain (D : Design) {θ : ℝ} (hθ : 1 ≤ θ) (hu : θ ≤ D.n) :
    ∃ (B : Shape) (w : Full D.Vec D.Vec B),
      B.μx = 1 ∧ B.μy = 1 ∧ B.Lx = 40000*D.M*(D.n*θ)*D.r^2 ∧
      B.Ly = 40000*D.M*(D.n/θ)*D.r^2 ∧ B.Lxy = 3*D.C*D.n ∧
      w.F = D.F θ 1 ∧ ContDiff ℝ ∞ (fun z : D.Vec × D.Vec ↦ w.F z.1 z.2) ∧
      SaddleAt w.F (center D) ∧ (∀ z, SaddleAt w.F z → z = center D) ∧
      ∀ (k : ℕ) (x y : D.Vec), x ∈ coordPrefix (D.size+1) k →
        y ∈ coordPrefix (D.size+1) k →
        w.gx x y ∈ coordPrefix (D.size+1) (k+1) ∧
        w.gy x y ∈ coordPrefix (D.size+1) (k+1) := by
  have hs : 1 ≤ D.n*θ/1 := by
    rw [div_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith [D.hn]) hθ
  have ht : 1 ≤ D.n*1/θ := by
    rw [mul_one]
    exact (one_le_div (by linarith : 0 < θ)).mpr hu
  have hm : 0 ≤ D.mix :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans D.hc.one)) D.np.le
  let B : Shape := ⟨1,1,D.diag θ 1,D.diag 1 θ,D.mix,one_pos,one_pos,D.diag_ge hs,D.diag_ge ht,hm⟩
  have hg := D.good hθ (le_refl 1) hs ht
  let w : Full D.Vec D.Vec B :=
    { F := D.F θ 1
      gx := D.grad θ 1
      gy := fun x y ↦ D.grad 1 θ y x
      grad_x := hg.x.diff
      grad_y := hg.y.diff
      sc_x := fun y ↦ models_strong (hg.x.model y)
      sc_y := fun x ↦ models_strong (hg.y.model x)
      lip_x := D.grad_joint hθ (le_refl 1) hs
      lip_y := fun x y u v ↦ (D.grad_joint (le_refl 1) hθ ht y x v u).trans_eq (add_comm _ _) }
  have hc : SaddleAt w.F (center D) := center_saddle D hθ (le_refl 1) hs ht
  refine ⟨B,w,rfl,rfl,?_,?_,rfl,rfl,contDiff_infty.mpr hg.sm,hc,?_,?_⟩
  · simp [B,Design.diag]
  · simp [B,Design.diag]
  · exact fun _ hz ↦ w.saddle_exists.unique hz hc
  · exact fun _ x y hx hy ↦ ⟨D.support θ 1 x y hx hy,D.support 1 θ y x hy hx⟩

end Saddle.Hard
