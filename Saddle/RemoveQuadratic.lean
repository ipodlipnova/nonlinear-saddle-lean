import Saddle.FullUpper
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Reduction from full objectives to instances with two known quadratic objectives. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Normalization Real Set
open scoped RealInnerProductSpace
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def quad (m : ℝ) (x : X) := m/2 * ‖x‖^2

theorem quad_grad (m : ℝ) (x : X) : HasGradientAt (quad m) (m • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m/2)
  have he : InnerProductSpace.toDual ℝ X (m • x) = (m/2) • (2 • innerSL ℝ x) := by
    ext y
    simp [two_smul]
    ring
  rw [he]
  exact h

omit [CompleteSpace X] in
theorem quad_sc (m : ℝ) : StrongConvexOn univ m (quad (X := X) m) := by
  rw [strongConvexOn_iff_convex]
  simp only [quad,sub_self]
  exact convexOn_const _ convex_univ

omit [CompleteSpace X] in
theorem quad_lip {m : ℝ} (hm : 0 ≤ m) (x y : X) :
    ‖m • x - m • y‖ ≤ m * ‖x-y‖ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hm]

theorem remove_grad {g : X → ℝ} {a x : X} (h : HasGradientAt g a x) (m b : ℝ) :
    HasGradientAt (fun u ↦ g u - quad m u + b) (a - m • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (h.hasFDerivAt.sub (quad_grad m x).hasFDerivAt).add_const b

omit [CompleteSpace X] in
theorem remove_lip {g : X → ℝ} {a : X → X} {m L : ℝ} (h : Models g a m L)
    (hl : m ≤ L) (x y : X) :
    ‖(a x - m • x) - (a y - m • y)‖ ≤ (L-m)*‖x-y‖ := by
  apply models_lipschitz (f := fun z ↦ g z - quad m z) (g := fun z ↦ a z - m • z)
    _ (sub_nonneg.mpr hl) x y
  intro u v
  obtain ⟨hl,hu⟩ := h u v
  have he : quad m v = quad m u + ⟪m • u, v-u⟫ + m/2*‖v-u‖^2 := by
    unfold quad
    rw [real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,
      norm_sub_rev v u,norm_sub_sq_real]
    ring
  rw [inner_sub_left]
  constructor <;> linarith only [he,hl,hu]

namespace Full
variable {B : Shape} (w : Full X Y B)

def coupling (x : X) (y : Y) := w.F x y - quad B.μx x + quad B.μy y

theorem negative (x : X) :
    (fun y ↦ -w.coupling x y) = (fun y ↦ -w.F x y - quad B.μy y + quad B.μx x) := by
  funext y
  unfold coupling
  ring

def separate : Instance X Y B.params where
  f := quad B.μx
  g := quad B.μy
  G := w.coupling
  df x := B.μx • x
  dg y := B.μy • y
  gx x y := w.gx x y - B.μx • x
  gy x y := w.gy x y - B.μy • y
  grad_f := quad_grad _
  grad_g := quad_grad _
  grad_x y x := remove_grad (w.grad_x y x) _ _
  grad_y x y := by rw [negative]; exact remove_grad (w.grad_y x y) _ _
  sc_f := quad_sc _
  sc_g := quad_sc _
  cv_x y := (strongConvexOn_iff_convex.mp (w.sc_x y)).add_const (quad B.μy y)
  cv_y x := by
    rw [negative]
    exact (strongConvexOn_iff_convex.mp (w.sc_y x)).add_const (quad B.μx x)
  lip_f := quad_lip B.hx.le
  lip_g := quad_lip B.hy.le
  lip_x x y u v := by
    apply (Residual.tri _ (w.gx u y - B.μx • u) _).trans
    apply add_le_add (remove_lip (w.modelX y) B.hLx x u)
    rw [sub_sub_sub_cancel_right]
    simpa [Shape.params] using w.lip_x u y u v
  lip_y x y u v := by
    apply (Residual.tri _ (w.gy u y - B.μy • y) _).trans
    apply add_le_add _ (remove_lip (w.modelY u) B.hLy y v)
    rw [sub_sub_sub_cancel_right]
    simpa [Shape.params] using w.lip_y x y u y

theorem same_objective : w.separate.objective = w.F := by
  funext x y
  simp only [Instance.objective, separate, coupling]
  ring

end Full
end Saddle.Oracle
