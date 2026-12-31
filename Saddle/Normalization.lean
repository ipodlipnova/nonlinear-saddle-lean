import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization and first-order bounds

All inequalities use real inner product spaces. The input for a strongly convex smooth
function is its two-sided quadratic model. Product norms and inner products are written
in coordinates to use the Euclidean direct sum throughout.
-/

noncomputable section
namespace Saddle.Normalization

open Real
open scoped RealInnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- First-order quadratic models of curvature μ and L. -/
def Models (f : X → ℝ) (g : X → X) (μ L : ℝ) : Prop :=
  ∀ x y, f x + ⟪g x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y ∧
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2

variable {f : X → ℝ} {g : X → X} {μ L : ℝ}

/-- The trial point is chosen after subtracting the affine support at v.
Taking t = 1 when L vanishes avoids division by zero. -/
theorem models_lipschitz (h : Models f g 0 L) (hL : 0 ≤ L) (u v : X) :
    ‖g u - g v‖ ≤ L * ‖u - v‖ := by
  let d := g u - g v
  have hd : ⟪g u, d⟫ - ⟪g v, d⟫ = ‖d‖ ^ 2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq d
  have trial (t : ℝ) :
      (t - L / 2 * t ^ 2) * ‖d‖ ^ 2 ≤ L / 2 * ‖u - v‖ ^ 2 := by
    have low := (h v (u - t • d)).1
    have up := (h u (u - t • d)).2
    rw [sub_right_comm, inner_sub_right, real_inner_smul_right] at low
    rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right, norm_neg,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at up
    linarith only [low, up, (h v u).2, congrArg (fun z : ℝ ↦ t * z) hd]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖d‖ ^ 2 ≤ _
  rcases hL.eq_or_lt with he | hp
  · rw [← he] at trial ⊢
    linarith only [trial 1]
  · have htrial := trial (1 / L)
    field_simp at htrial
    linarith only [htrial]

/-- A normalized argument is mapped back to the original coordinates. -/
def unscale (μ : ℝ) (x : X) : X := (1 / √μ) • x

def remainder (f : X → ℝ) (μ : ℝ) (x : X) : ℝ := f (unscale μ x) - ‖x‖ ^ 2 / 2

def remainderGrad (g : X → X) (μ : ℝ) (x : X) : X := (1 / √μ) • g (unscale μ x) - x

theorem unscale_dist (μ : ℝ) (x y : X) :
    ‖unscale μ x - unscale μ y‖ = 1 / √μ * ‖x - y‖ := by
  unfold unscale
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem quadratic (u v : X) :
    ‖u‖ ^ 2 / 2 = ‖v‖ ^ 2 / 2 + ⟪v, u - v⟫ + ‖u - v‖ ^ 2 / 2 := by
  rw [norm_sub_rev u v, norm_sub_sq_real v u, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

/-- Subtracting the unit quadratic after the coordinate change gives L / μ - 1. -/
theorem remainder_models (hμ : 0 < μ) (h : Models f g μ L) :
    Models (remainder f μ) (remainderGrad g μ) 0 (L / μ - 1) := by
  intro x y
  obtain ⟨hl, hu⟩ := h (unscale μ x) (unscale μ y)
  have he : ⟪g (unscale μ x), unscale μ y - unscale μ x⟫ =
      1 / √μ * ⟪g (unscale μ x), y - x⟫ := by
    unfold unscale
    rw [← smul_sub, real_inner_smul_right]
  have hs : ‖unscale μ y - unscale μ x‖ ^ 2 = 1 / μ * ‖y - x‖ ^ 2 := by
    rw [unscale_dist, mul_pow, div_pow, one_pow, Real.sq_sqrt hμ.le]
  rw [he, hs] at hl hu
  unfold remainder remainderGrad
  rw [inner_sub_left, real_inner_smul_left]
  have hc : μ / 2 * (1 / μ * ‖y - x‖ ^ 2) = ‖y - x‖ ^ 2 / 2 := by field_simp
  rw [show L / 2 * (1 / μ * ‖y - x‖ ^ 2) = L / μ / 2 * ‖y - x‖ ^ 2 by ring] at hu
  constructor <;> linarith only [hl, hu, hc, quadratic y x]

theorem remainder_lipschitz (hμ : 0 < μ) (hL : μ ≤ L) (h : Models f g μ L) (u v : X) :
    ‖remainderGrad g μ u - remainderGrad g μ v‖ ≤ (L / μ - 1) * ‖u - v‖ :=
  models_lipschitz (remainder_models hμ h) (sub_nonneg.mpr (one_le_div hμ |>.mpr hL)) u v

theorem affine_endpoint (hμ : 0 < μ) (h : Models f g μ μ) (u v : X) :
    remainderGrad g μ u = remainderGrad g μ v ∧
    remainder f μ v = remainder f μ u + ⟪remainderGrad g μ u, v - u⟫ := by
  have hl := remainder_lipschitz hμ le_rfl h u v
  obtain ⟨h₁, h₂⟩ := remainder_models hμ h u v
  rw [div_self hμ.ne'] at hl h₂
  exact ⟨sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hl)), by linarith⟩

variable {G : X → Y → ℝ} {gx : X → Y → X} {gy : X → Y → Y}
  {D E F μx μy : ℝ}

/-- The scaled x-gradient. The y-gradient is obtained by interchanging the two arguments. -/
def scaledPartial (gx : X → Y → X) (μx μy : ℝ) (x : X) (y : Y) : X :=
  (1 / √μx) • gx (unscale μx x) (unscale μy y)

theorem scaled_bound (hx : 0 < μx) (_hy : 0 < μy)
    (h : ∀ x y u v, ‖gx x y - gx u v‖ ≤ D * ‖x - u‖ + F * ‖y - v‖)
    (x u : X) (y v : Y) :
    ‖scaledPartial gx μx μy x y - scaledPartial gx μx μy u v‖ ≤
      D / μx * ‖x - u‖ + F / √(μx * μy) * ‖y - v‖ := by
  have h₁ := h (unscale μx x) (unscale μy y) (unscale μx u) (unscale μy v)
  rw [unscale_dist, unscale_dist] at h₁
  unfold scaledPartial
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1 / √μx)).trans_eq ?_
  rw [Real.sqrt_mul hx.le]
  have h₂ : (1 / √μx) ^ 2 = 1 / μx := by rw [div_pow, one_pow, Real.sq_sqrt hx.le]
  calc
    _ = (1 / √μx) ^ 2 * D * ‖x - u‖ + F / (√μx * √μy) * ‖y - v‖ := by ring
    _ = _ := by rw [h₂]; ring

/-- Monotonicity of the saddle operator (gx, -gy), using only the two supports. -/
theorem coupling_mono
    (cx : ∀ x y u, G x y + ⟪gx x y, u - x⟫ ≤ G u y)
    (cy : ∀ x y v, G x v ≤ G x y + ⟪gy x y, v - y⟫)
    (x u : X) (y v : Y) :
    0 ≤ ⟪gx x y - gx u v, x - u⟫ + ⟪-gy x y - -gy u v, y - v⟫ := by
  have h₁ := cx x y u
  have h₂ := cy x y v
  rw [← neg_sub x u, inner_neg_right] at h₁
  rw [← neg_sub y v, inner_neg_right] at h₂
  rw [inner_sub_left, inner_sub_left, inner_neg_left, inner_neg_left]
  linarith only [h₁, h₂, cx u v x, cy u v y]

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
/-- Joint Lipschitz bound in the Euclidean product norm. -/
theorem coupling_lipschitz (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hx : ∀ x y u v, ‖gx x y - gx u v‖ ≤ D * ‖x - u‖ + F * ‖y - v‖)
    (hy : ∀ x y u v, ‖gy x y - gy u v‖ ≤ F * ‖x - u‖ + E * ‖y - v‖)
    (x u : X) (y v : Y) :
    √(‖gx x y - gx u v‖ ^ 2 + ‖-gy x y - -gy u v‖ ^ 2) ≤
      (max D E + F) * √(‖x - u‖ ^ 2 + ‖y - v‖ ^ 2) := by
  have hM : 0 ≤ max D E := hD.trans (le_max_left _ _)
  have h₁ := (hx x y u v).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left D E) (norm_nonneg (x - u))) _)
  have h₂ := (hy x y u v).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right D E) (norm_nonneg (y - v))) _)
  rw [neg_sub_neg, norm_sub_rev (gy u v), Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (by positivity)]
  have hs := mul_nonneg (mul_nonneg hM hF) (sq_nonneg (‖x - u‖ - ‖y - v‖))
  linarith only [hs, (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h₁)).mpr h₁,
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h₂)).mpr h₂]

/-- Equality of errors before and after the coordinate change. -/
theorem scaled_error (hx : 0 < μx) (hy : 0 < μy) (x u : X) (y v : Y) :
    ‖√μx • x - √μx • u‖ ^ 2 + ‖√μy • y - √μy • v‖ ^ 2 =
      μx * ‖x - u‖ ^ 2 + μy * ‖y - v‖ ^ 2 := by
  simp only [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

end Saddle.Normalization
