import Saddle.Energy
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Hölder data and stage parameters

The oracle uses one fixed subgradient at each point. No agreement with a subgradient
certifying optimality at the saddle is imposed. The convention for real powers gives
the stated parameters at exponent one without a case split.
-/
noncomputable section
namespace Saddle.Holder

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global supporting hyperplane. -/
def Supports (p : E → ℝ) (x a : E) : Prop := ∀ y, p x + ⟪a, y - x⟫ ≤ p y

/-- The Hölder and subgradient conditions for a single normalized remainder. -/
structure Data (p : E → ℝ) (s : E → E) (v H : ℝ) : Prop where
  lower : ∀ x, Supports p x (s x)
  bound : ∀ x y, x ≠ y → ‖s x - s y‖ ≤ H * ‖x - y‖ ^ v
  vn : 0 ≤ v
  vu : v ≤ 1
  hn : 0 ≤ H

def theta (v : ℝ) := (1 - v) / (1 + 3 * v)

def size (v H R : ℝ) :=
  (200 * (1 - v) / (1 + v)) ^ theta v * H ^ (2 / (1 + 3 * v)) / R ^ theta v

def modelL (v H δ : ℝ) :=
  ((1 - v) / (2 * (1 + v) * δ)) ^ ((1 - v) / (1 + v)) * H ^ (2 / (1 + v))

theorem theta_mem {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ theta v ∧ theta v ≤ 1 := by
  unfold theta
  exact ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr
    (by linarith)⟩

theorem size_one (H R : ℝ) : size 1 H R = Real.sqrt H := by
  rw [Real.sqrt_eq_rpow]
  norm_num [size, theta]

theorem modelL_one (H δ : ℝ) : modelL 1 H δ = H := by
  norm_num [modelL]

variable {p : E → ℝ} {s : E → E} {v H : ℝ}

theorem Data.all_bound (d : Data p s v H) (x y : E) :
    ‖s x - s y‖ ≤ H * ‖x - y‖ ^ v := by
  by_cases e : x = y
  · rw [e, sub_self, norm_zero]
    exact mul_nonneg d.hn (Real.rpow_nonneg (norm_nonneg _) _)
  exact d.bound x y e

theorem Supports.mono {x a y b : E} (ha : Supports p x a) (hb : Supports p y b) :
    0 ≤ ⟪a - b, x - y⟫ := by
  have h := ha y
  rw [← neg_sub x y, inner_neg_right] at h
  rw [inner_sub_left]
  linarith only [h, hb x]

/-- At exponent zero the selection bound controls every subgradient,
even for two subgradients at the very same point. -/
theorem Data.diameter (d : Data p s 0 H) {x a y b : E}
    (ha : Supports p x a) (hb : Supports p y b) : ‖a - b‖ ≤ H := by
  let z := a - b
  have hx := (d.lower (x + z)).mono ha
  have hy := hb.mono (d.lower (y - z))
  rw [add_sub_cancel_left, inner_sub_left] at hx
  rw [sub_sub_cancel, inner_sub_left] at hy
  have h : ‖z‖ ^ 2 ≤ ⟪s (x + z) - s (y - z), z⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    rw [inner_sub_left]
    linarith only [hx, hy]
  have hH := d.all_bound (x + z) (y - z)
  rw [Real.rpow_zero, mul_one] at hH
  have he := h.trans (((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_right hH (norm_nonneg z)))
  change ‖z‖ ≤ H
  rcases (norm_nonneg z).eq_or_lt with hh | hh
  · rw [← hh]
    exact d.hn
  rw [sq] at he
  exact le_of_mul_le_mul_right he hh

theorem Data.constant (d : Data p s v 0) (x y : E) : s x = s y := by
  simpa [sub_eq_zero] using d.all_bound x y

theorem Data.affine (d : Data p s v 0) (x y : E) :
    p y = p x + ⟪s x, y - x⟫ := by
  have h := d.lower y x
  rw [d.constant y x, ← neg_sub y x, inner_neg_right] at h
  linarith only [h, d.lower x y]

end Saddle.Holder
