import Saddle.HolderNormalize
import Saddle.RemoveQuadratic
import Saddle.TraceUpper

/-!
# Lifting the exact coupling and returning to the original coordinates

The auxiliary deterministic instance has two known quadratic terms. It is
only used for its third oracle. The two sampled remainders are separate data.
-/
noncomputable section
namespace Saddle.Holder
open Saddle.Energy Saddle.Oracle Saddle.Normalization
open Set Real

variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

structure Raw (X Y : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (A : Params) where
  G : X → Y → ℝ
  gx : X → Y → X
  gy : X → Y → Y
  grad_x : ∀ y x, HasGradientAt (fun u ↦ G u y) (gx x y) x
  grad_y : ∀ x y, HasGradientAt (fun v ↦ -G x v) (gy x y) y
  cv_x : ∀ y, ConvexOn ℝ univ (fun u ↦ G u y)
  cv_y : ∀ x, ConvexOn ℝ univ (fun v ↦ -G x v)
  lip_x : ∀ x y u v, ‖gx x y - gx u v‖ ≤ A.Lxx * ‖x - u‖ + A.Lxy * ‖y - v‖
  lip_y : ∀ x y u v, ‖gy x y - gy u v‖ ≤ A.Lxy * ‖x - u‖ + A.Lyy * ‖y - v‖

variable {A : Params}
namespace Raw
variable (w : Raw X Y A)

def lift : Instance X Y A where
  f := quad A.μx
  g := quad A.μy
  G := w.G
  df x := A.μx • x
  dg y := A.μy • y
  gx := w.gx
  gy := w.gy
  grad_f := quad_grad _
  grad_g := quad_grad _
  grad_x := w.grad_x
  grad_y := w.grad_y
  sc_f := quad_sc _
  sc_g := quad_sc _
  cv_x := w.cv_x
  cv_y := w.cv_y
  lip_f x y := (quad_lip A.hx.le x y).trans (mul_le_mul_of_nonneg_right A.hf (norm_nonneg _))
  lip_g x y := (quad_lip A.hy.le x y).trans (mul_le_mul_of_nonneg_right A.hg (norm_nonneg _))
  lip_x := w.lip_x
  lip_y := w.lip_y

theorem normalized_query (z : Pair X Y) :
    phi (Instance.link A) w.lift z =
      pair ((1 / √A.μx) • w.gx (unscale A.μx z.fst) (unscale A.μy z.snd))
        ((1 / √A.μy) • w.gy (unscale A.μx z.fst) (unscale A.μy z.snd)) := rfl

def value (p : X → ℝ) (q : Y → ℝ) (x : X) (y : Y) :=
  quad A.μx x + p x + w.G x y - (quad A.μy y + q y)

omit [CompleteSpace X] in
theorem unscale_mul {μ : ℝ} (hμ : 0 < μ) (x : X) :
    unscale μ (√μ • x) = x := by
  rw [unscale, smul_smul, one_div, inv_mul_cancel₀ (sqrt_pos_of_pos hμ).ne', one_smul]

omit [CompleteSpace X] in
theorem mul_unscale {μ : ℝ} (hμ : 0 < μ) (x : X) :
    √μ • unscale μ x = x := by
  rw [unscale, smul_smul, one_div, mul_inv_cancel₀ (sqrt_pos_of_pos hμ).ne', one_smul]

theorem normalized_value (p : X → ℝ) (q : Y → ℝ) (x : X) (y : Y) :
    objective (Instance.link A) w.lift (scaledValue A.μx p) (scaledValue A.μy q)
      (√A.μx • x) (√A.μy • y) = w.value p q x y := by
  change ‖√A.μx • x‖ ^ 2 / 2 + p (unscale A.μx (√A.μx • x)) +
    w.G (unscale A.μx (√A.μx • x)) (unscale A.μy (√A.μy • y)) -
      (‖√A.μy • y‖ ^ 2 / 2 + q (unscale A.μy (√A.μy • y))) = _
  rw [unscale_mul A.hx, unscale_mul A.hy, norm_smul, norm_smul,
    Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow, mul_pow, Real.sq_sqrt A.hx.le, Real.sq_sqrt A.hy.le]
  unfold value quad
  ring

theorem original_strict {p : X → ℝ} {q : Y → ℝ} {z : Pair X Y}
    (h : Solution (Instance.link A) w.lift (scaledValue A.μx p) (scaledValue A.μy q) z) :
    StrictAt A (w.value p q) (fromScaled A z) := by
  intro x y
  have hh := h.strict (√A.μx • x) (√A.μy • y)
  change w.value p q (unscale A.μx z.fst) y +
    A.μy / 2 * ‖y - unscale A.μy z.snd‖ ^ 2 ≤
      w.value p q (unscale A.μx z.fst) (unscale A.μy z.snd) ∧
    w.value p q (unscale A.μx z.fst) (unscale A.μy z.snd) +
      A.μx / 2 * ‖x - unscale A.μx z.fst‖ ^ 2 ≤ w.value p q x (unscale A.μy z.snd)
  rw [← w.normalized_value, ← w.normalized_value, ← w.normalized_value,
    mul_unscale A.hx, mul_unscale A.hy]
  have hid {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {μ : ℝ} (hμ : 0 < μ) (u v : E) :
      μ / 2 * ‖u - unscale μ v‖ ^ 2 = ‖√μ • u - v‖ ^ 2 / 2 := by
    have e : √μ • u - v = √μ • (u - unscale μ v) := by rw [smul_sub, mul_unscale hμ]
    rw [e, norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), mul_pow, Real.sq_sqrt hμ.le]
    ring
  rw [hid A.hy, hid A.hx]
  exact hh

theorem original_exists [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {p : X → ℝ} {q : Y → ℝ} {a : X → X} {b : Y → Y} {v u H K : ℝ}
    (hp : Data p a v H) (hq : Data q b u K) : ∃! z, SaddleAt (w.value p q) z := by
  obtain ⟨z, hz, _⟩ := solution_exists (Instance.link A) w.lift
    (hp.rescale A.hx).lower (hq.rescale A.hy).lower
  exact ⟨fromScaled A z, (w.original_strict (p := p) (q := q) hz).unique⟩

end Raw
end Saddle.Holder
