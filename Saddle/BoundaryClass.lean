import Saddle.Border

noncomputable section
namespace Saddle.Hard.Sample
open Real Saddle.Oracle
open scoped RealInnerProductSpace
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : Params} {B : Shape}

theorem axes {D : E → H → ℝ} {a b : ℝ} {g : H → E} {h : E → H}
    (hx : axisModel D a g) (hy : axisModel (Function.swap D) b h)
    (he : a = 0 ∨ b = 0) : linearLeft D ∧ linearLeft (Function.swap D) := by
  rcases he with rfl|rfl
  · exact ⟨hx.zero,hx.zero.other hy⟩
  · exact ⟨hy.zero.other hx,hy.zero⟩

variable [CompleteSpace E] [CompleteSpace H]
theorem coupling_boundary (w : Instance E H A) (he : A.Lxx = 0 ∨ A.Lyy = 0) :
    separableWithBilinear w.G := by
  have hx : axisModel (rect w.G) A.Lxx (fun y ↦ w.gx 0 y - w.gx 0 0) := by
    intro x y
    have hu := w.modelX y 0 x
    have hv := w.modelX 0 0 x
    simp only [sub_zero,zero_div,zero_mul,add_zero] at hu hv
    rw [rect,inner_sub_left,abs_le];constructor <;> linarith
  have hy : axisModel (Function.swap (rect w.G)) A.Lyy (fun x ↦ w.gy 0 0 - w.gy x 0) := by
    intro y x
    have hu := w.modelY x 0 y
    have hv := w.modelY 0 0 y
    simp only [sub_zero,zero_div,zero_mul,add_zero] at hu hv
    simp only [Function.swap,rect,inner_sub_left,abs_le];constructor <;> linarith
  exact to_bilinear (axes hx hy he).1 (axes hx hy he).2

theorem full_boundary (w : Full E H B) (he : B.Lx = B.μx ∨ B.Ly = B.μy) :
    separableWithBilinear w.F := by
  have hx : axisModel (rect w.F) (B.Lx - B.μx) (fun y ↦ w.gx 0 y - w.gx 0 0) := by
    intro x y
    have hu := w.modelX y 0 x
    have hv := w.modelX 0 0 x
    simp only [sub_zero] at hu hv
    rw [rect,inner_sub_left,abs_le];constructor <;> linarith
  have hy : axisModel (Function.swap (rect w.F)) (B.Ly - B.μy) (fun x ↦ w.gy 0 0 - w.gy x 0) := by
    intro y x
    have hu := w.modelY x 0 y
    have hv := w.modelY 0 0 y
    simp only [sub_zero] at hu hv
    simp only [Function.swap,rect,inner_sub_left,abs_le];constructor <;> linarith
  obtain ⟨hx',hy'⟩ := axes hx hy (he.imp sub_eq_zero.mpr sub_eq_zero.mpr)
  exact to_bilinear hx' hy'

def NonbilinearClass (B : Shape) :=
  ∃ (d e : ℕ) (w : Full (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin e)) B),
    ¬ separableWithBilinear w.F
def NonbilinearCoupling (A : Params) :=
  ∃ (d e : ℕ) (w : Instance (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin e)) A),
    ¬ separableWithBilinear w.G

theorem nonlinear_region (h : NonbilinearClass B) : region B := by
  by_contra hn
  obtain ⟨d,e,w,hw⟩ := h
  exact hw (full_boundary w (boundary hn).1)

theorem nonlinear_positive (h : NonbilinearCoupling A) : 0 < A.Lxx ∧ 0 < A.Lyy := by
  obtain ⟨d,e,w,hw⟩ := h
  exact ⟨lt_of_le_of_ne A.hxx (fun he ↦ hw (coupling_boundary w (Or.inl he.symm))),
    lt_of_le_of_ne A.hyy (fun he ↦ hw (coupling_boundary w (Or.inr he.symm)))⟩

end Saddle.Hard.Sample
