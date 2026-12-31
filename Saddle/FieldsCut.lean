import Saddle.Admissible

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

def payoff (J : Pt d → ℝ) (x y : V d) := J (pair x y)
def gx (J : Pt d → ℝ) (x y : V d) := (gradient J (pair x y)).fst
def gy (J : Pt d → ℝ) (y x : V d) := -(gradient J (pair x y)).snd

variable {J : Pt d → ℝ}
theorem directional (hj : C2 J) (z v : Pt d) :
    Ds J z v = ⟪(gradient J z).fst,v.fst⟫ + ⟪(gradient J z).snd,v.snd⟫ := by
  rw [Ds,(hj.differentiable (by norm_num) z).hasGradientAt.hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply,WithLp.prod_inner_apply]
  rfl

theorem DX (hj : C2 J) (z : Pt d) (v : V d) :
    Ds J z (X v) = ⟪gx J z.fst z.snd,v⟫ := by
  rw [directional hj]
  change ⟪_,v⟫ + ⟪(gradient J z).snd,(0:V d)⟫ = _
  rw [inner_zero_right,add_zero];rfl

theorem DY (hj : C2 J) (z : Pt d) (v : V d) :
    Ds J z (Y v) = -⟪gy J z.snd z.fst,v⟫ := by
  rw [directional hj]
  change ⟪(gradient J z).fst,(0:V d)⟫ + ⟪_,v⟫ = _
  rw [inner_zero_right,zero_add,gy,inner_neg_left,neg_neg];rfl

theorem partial_X (hj : C2 J) (y x : V d) :
    HasGradientAt (fun u ↦ J (pair u y)) (gx J x y) x := by
  let f := fun u ↦ J (pair u y)
  have hc : C2 f := hj.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ (V d) (V d)).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const))
  have hg (u) : HasGradientAt f (gradient f u) u :=
    (hc.differentiable (by norm_num) u).hasGradientAt
  have he : gradient f x = gx J x y := by
    apply ext_inner_right ℝ
    intro v
    have hh := line_derivative hg x v 0
    simp only [zero_smul,add_zero] at hh
    have h1 := (hess_jet hj (pair x y) (X v)).first
    simp only [xline,DX hj] at h1
    exact hh.unique h1
  rw [← he];exact hg x

theorem partial_Y (hj : C2 J) (x y : V d) :
    HasGradientAt (fun u ↦ -J (pair x u)) (gy J y x) y := by
  let f := fun u ↦ -J (pair x u)
  have hc : C2 f := (hj.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ (V d) (V d)).symm.contDiff.comp
    (contDiff_const.prodMk contDiff_id))).neg
  have hg (u) : HasGradientAt f (gradient f u) u :=
    (hc.differentiable (by norm_num) u).hasGradientAt
  have he : gradient f y = gy J y x := by
    apply ext_inner_right ℝ
    intro v
    have hh := line_derivative hg y v 0
    simp only [zero_smul,add_zero] at hh
    have h1 := (hess_jet hj (pair x y) (Y v)).first
    simp only [yline,DY hj] at h1
    exact hh.unique (by simpa only [neg_neg] using! h1.neg)
  rw [← he];exact hg y

theorem from_test {x : E} (hm : 0 ≤ M) (h : ∀ v, |⟪x,v⟫| ≤ M*‖v‖) : ‖x‖ ≤ M := by
  rcases (norm_nonneg x).eq_or_lt with hz|hz
  · exact hz.ge.trans hm
  · apply le_of_mul_le_mul_right _ hz
    have ht := h x
    rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at ht;exact ht

theorem lift_control (hj : CurvatureOK a b c J) (hc : 0 ≤ c) :
    Good a b c (payoff J) (gx J) (gy J) := by
  have hf := hj.sm 2
  refine ⟨fun n ↦ (hj.sm n).comp (WithLp.prodContinuousLinearEquiv 2 ℝ (V d) (V d)).symm.contDiff,
    ⟨partial_X hf,?_,?_⟩,⟨partial_Y hf,?_,?_⟩⟩
  · intro y
    apply line_models (partial_X hf y)
    intro x v
    have he := hess_jet hf (pair x y) (X v)
    simp only [xline] at he
    exact ⟨_,_,he,by simpa only [one_mul] using hj.xx (pair x y) v⟩
  · intro x y w
    apply from_test (mul_nonneg hc (norm_nonneg _))
    intro v
    obtain ⟨t,_,_,ht⟩ := mvt _ _ (test_deriv hf (pair x w) (Y (y-w)) (X v))
    rw [hess_sym hf] at ht
    have hb := hj.xy (pair x w+t • Y (y-w)) v (y-w)
    have he : pair x w + Y (y-w) = pair x y := by apply same_pair <;> simp [Y,pair]
    simp only [one_smul,zero_smul,add_zero,he,DX hf] at ht
    change ⟪gx J x y,v⟫ - ⟪gx J x w,v⟫ = _ at ht
    rw [inner_sub_left,ht,mul_assoc,mul_comm ‖y-w‖,← mul_assoc]
    exact hb
  · intro x
    apply line_models (partial_Y hf x)
    intro y v
    have he := (hess_jet hf (pair x y) (Y v)).scale (-1)
    simp only [yline,neg_one_mul] at he
    exact ⟨_,_,he,by simpa only [one_mul] using hj.yy (pair x y) v⟩
  · intro y x w
    apply from_test (mul_nonneg hc (norm_nonneg _))
    intro v
    obtain ⟨t,_,_,ht⟩ := mvt _ _ (test_deriv hf (pair w y) (X (x-w)) (Y v))
    have hb := hj.xy (pair w y+t • X (x-w)) (x-w) v
    have he : pair w y + X (x-w) = pair x y := by apply same_pair <;> simp [X,pair]
    simp only [one_smul,zero_smul,add_zero,he,DY hf] at ht
    change -⟪gy J y x,v⟫ - -⟪gy J y w,v⟫ = _ at ht
    rw [inner_sub_left,← abs_neg,show -(⟪gy J y x,v⟫ - ⟪gy J y w,v⟫) = _ by
      exact (show -(⟪gy J y x,v⟫ - ⟪gy J y w,v⟫) = -⟪gy J y x,v⟫ - -⟪gy J y w,v⟫ by ring),ht]
    exact hb
end Sample
end Saddle.Hard
