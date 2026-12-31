import Saddle.HistoryCoupling

noncomputable section
namespace Saddle.Hard.Sample
open Real Saddle.Oracle
open scoped RealInnerProductSpace
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : Params} {B : Shape}

/-- The nonseparable part, in a convention that removes both axis restrictions. -/
def rect (F : E → H → ℝ) (x : E) (y : H) := F x y - F x 0 - F 0 y + F 0 0

def linearLeft (D : E → H → ℝ) :=
  ∀ (x x' : E) (t : ℝ) (y : H), D (x+t • x') y = D x y + t*D x' y

def axisModel (D : E → H → ℝ) (L : ℝ) (g : H → E) :=
  ∀ x y, |D x y - ⟪g y,x⟫| ≤ L/2*‖x‖^2

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem axisModel.zero {D : E → H → ℝ} {g : H → E}
    (h : axisModel D 0 g) : linearLeft D := by
  have he (x y) : D x y = ⟪g y,x⟫ := sub_eq_zero.mp
    (abs_nonpos_iff.mp (by simpa using h x y))
  intro x x' t y
  rw [he,he,he,inner_add_right,real_inner_smul_right]

theorem unbounded_scale {u b : ℝ} (h : ∀ t : ℝ, |t*u| ≤ b) : u = 0 := by
  by_contra hu
  have h' := (le_abs_self _).trans (h ((b+1)/u))
  rw [div_mul_cancel₀ _ hu] at h'
  linarith

/-- Global bounds on the other diagonal force linearity in that argument as well. -/
theorem linearLeft.other {D : E → H → ℝ} {L : ℝ} {g : E → H}
    (h : linearLeft D) (hk : axisModel (Function.swap D) L g) :
    linearLeft (Function.swap D) := by
  intro y v a x
  have hs (t : ℝ) (z : H) : D (t • x) z = t*D x z := by
    have hh := h 0 0 1 z
    simp only [one_smul,add_zero,one_mul] at hh
    simpa only [zero_add,show D 0 z = 0 by linarith] using h 0 x t z
  apply sub_eq_zero.mp
  apply unbounded_scale (b:=L/2*‖y+a • v‖^2 + L/2*‖y‖^2 + |a| *(L/2*‖v‖^2))
  intro t
  have h1 := hk (y+a • v) (t • x)
  have h2 := hk y (t • x)
  have h3 := mul_le_mul_of_nonneg_left (hk v (t • x)) (abs_nonneg a)
  rw [← abs_mul] at h3
  simp only [Function.swap,hs,inner_add_right,real_inner_smul_right,abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1,h2,h3]

def separableWithBilinear (F : E → H → ℝ) :=
  ∃ K : E →ₗ[ℝ] H →ₗ[ℝ] ℝ, ∀ x y, F x y = F x 0 + F 0 y - F 0 0 + K x y

theorem to_bilinear {F : E → H → ℝ} (hx : linearLeft (rect F))
    (hy : linearLeft (Function.swap (rect F))) : separableWithBilinear F := by
  have aux {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (g : X → ℝ)
      (hg : ∀ u v : X, ∀ t : ℝ, g (u+t • v) = g u + t*g v) :
      ∃ L : X →ₗ[ℝ] ℝ, ∀ u, L u = g u := by
    have hh := hg 0 0 1
    simp only [one_smul,add_zero,one_mul] at hh
    refine ⟨{ toFun := g, map_add' := fun u v ↦ ?_, map_smul' := fun t v ↦ ?_ },fun _ ↦ rfl⟩
    · simpa using hg u v 1
    · simpa [show g 0 = 0 by linarith] using hg 0 v t
  choose L hL using fun x ↦ aux (rect F x) (fun u v t ↦ hy u v t x)
  have h : ∀ (u v : E) (t : ℝ), L (u+t • v) = L u + t • L v := by
    intro u v t;ext y
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hL,hx u v t y]
  have hz : L 0 = 0 := by ext y;rw [hL];simp [rect]
  refine ⟨{toFun := L, map_add' := fun u v ↦ ?_, map_smul' := fun t v ↦ ?_ },?_⟩
  · simpa using h u v 1
  · simpa [hz] using h 0 v t
  · intro x y
    change F x y = _ + L x y
    rw [hL,rect];ring
end Saddle.Hard.Sample
