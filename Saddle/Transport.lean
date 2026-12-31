import Saddle.Regimes
import Saddle.FullUpper

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

open Saddle.Oracle Saddle.Resisting Saddle.Normalization
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {B : Shape} {μ ν L H : ℝ} {F : E → E → ℝ} {g h : E → E → E}


def pre (μ : ℝ) (R : E ≃ₗᵢ[ℝ] E) (x : E) := R.symm (√μ • x)
def post (μ : ℝ) (R : E ≃ₗᵢ[ℝ] E) (x : E) := √μ • R x

variable (R S : E ≃ₗᵢ[ℝ] E)
omit [CompleteSpace E] in
theorem pre_norm (μ : ℝ) (x y : E) : ‖pre μ R x - pre μ R y‖ = √μ*‖x-y‖ := by
  rw [pre,pre,← map_sub,LinearIsometryEquiv.norm_map,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]

omit [CompleteSpace E] in
theorem post_norm (μ : ℝ) (x y : E) : ‖post μ R x - post μ R y‖ = √μ*‖x-y‖ := by
  rw [post,post,← smul_sub,norm_smul,← map_sub,LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]

omit [CompleteSpace E] in
theorem adj (μ : ℝ) (x y : E) : ⟪post μ R x,y⟫ = ⟪x,pre μ R y⟫ := by
  rw [post,pre,real_inner_smul_left,R.inner_map_eq_flip,map_smul,real_inner_smul_right]

theorem pull_gradient {f : E → ℝ} {u x : E} (hf : HasGradientAt f u (pre μ R x)) :
    HasGradientAt (fun v ↦ f (pre μ R v)) (post μ R u) x := by
  let A : E →L[ℝ] E := R.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (√μ • ContinuousLinearMap.id ℝ E)
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  convert! hf.comp x A.hasFDerivAt using 1
  ext v
  exact adj R μ u v

omit [CompleteSpace E] in
theorem pull_strong {f : E → ℝ} {u : E → E} (hm : 0 < μ)
    (hf : Models f u 1 L) : StrongConvexOn Set.univ μ (fun x ↦ f (pre μ R x)) := by
  apply models_strong (g:=fun x ↦ post μ R (u (pre μ R x))) (L:=L*μ)
  intro x y
  have he : pre μ R (y-x) = pre μ R y - pre μ R x := by rw [pre,pre,pre,smul_sub,map_sub]
  have hx := hf (pre μ R x) (pre μ R y)
  rw [pre_norm,mul_pow,sq_sqrt hm.le] at hx
  simp only [adj,he]
  constructor <;> linarith only [hx.1,hx.2]

def gradPull (μ ν : ℝ) (R S : E ≃ₗᵢ[ℝ] E) (g : E → E → E) (x y : E) :=
  post μ R (g (pre μ R x) (pre ν S y))

theorem pull_lip (hm : 0 < μ) (hn : 0 < ν) (hl : μ ≤ L)
    (hf : SectionOK (L/μ) (H/√(μ*ν)) F g) (x y u v : E) :
    ‖gradPull μ ν R S g x y - gradPull μ ν R S g u v‖ ≤ L*‖x-u‖ + H*‖y-v‖ := by
  have hx := models_lip (hf.model (pre ν S y)) zero_le_one
    (div_nonneg (hm.le.trans hl) hm.le) (pre μ R x) (pre μ R u)
  have hy := hf.cross (pre μ R u) (pre ν S y) (pre ν S v)
  simp only [pre_norm] at hx hy
  rw [gradPull,gradPull,post_norm]
  apply (mul_le_mul_of_nonneg_left ((Residual.tri _ _ _).trans (add_le_add hx hy))
    (sqrt_nonneg μ)).trans
  rw [sqrt_mul hm.le]
  apply le_of_eq
  field_simp
  ring_nf
  rw [sq_sqrt hm.le];ring

def raw (B : Shape) (R : Bases E) (F : E → E → ℝ) (x y : E) :=
  F (pre B.μx R.1 x) (pre B.μy R.2 y)

def Good.realize (hf : Good (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy)) F g h)
    (R : Bases E) : Full E E B where
  F := raw B R F
  gx := gradPull B.μx B.μy R.1 R.2 g
  gy := fun x y ↦ gradPull B.μy B.μx R.2 R.1 h y x
  grad_x _ _ := pull_gradient _ (hf.x.diff _ _)
  grad_y _ _ := pull_gradient _ (hf.y.diff _ _)
  sc_x _ := pull_strong _ B.hx (hf.x.model _)
  sc_y _ := pull_strong _ B.hy (hf.y.model _)
  lip_x := pull_lip _ _ B.hx B.hy B.hLx hf.x
  lip_y x y u v := by
    rw [add_comm]
    exact pull_lip _ _ B.hy B.hx B.hLy (by rw [mul_comm B.μy];exact hf.y :
      SectionOK _ _ (fun y x ↦ -F x y) h) y x v u

end Saddle.Hard
