import Saddle.Adaptive
import Saddle.Normalization
import Saddle.Energy

/-! Smooth remainders with a common public curvature bound and a gradient program. -/
noncomputable section
namespace Saddle.Oracle

open scoped RealInnerProductSpace
open Saddle.Energy Saddle.Budgets

variable {Ω U E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {O : System Ω U} {K D : Bill} {P Q : ℝ}

structure Term (O : System Ω U) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ℝ) (K : Bill) where
  fn : Ω → Smooth E
  level : ∀ w, (fn w).L = P
  pos : 0 ≤ P
  fee : 0 ≤ K
  read : ∀ z, Read O K (fun w ↦ (fn w).grad z)

namespace Term
variable (p : Term O E P K)

theorem lip (w : Ω) (x y : E) :
    ‖(p.fn w).grad x - (p.fn w).grad y‖ ≤ P * ‖x-y‖ := by
  apply Normalization.models_lipschitz (f := (p.fn w).val) _ p.pos
  intro u v
  constructor
  · simpa using (p.fn w).lower u v
  · simpa only [p.level] using (p.fn w).upper u v

theorem mono (w : Ω) (x y : E) : 0 ≤ ⟪(p.fn w).grad x - (p.fn w).grad y, x-y⟫ := by
  have hx := (p.fn w).lower x y
  rw [← neg_sub x y, inner_neg_right] at hx
  rw [inner_sub_left]
  linarith only [hx, (p.fn w).lower y x]

def zero (O : System Ω U) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Term O E 0 0 where
  fn _ := zeroSmooth E
  level _ := rfl
  pos := le_rfl
  fee := le_rfl
  read _ := Read.const O 0

/-- A public linear shift and division of the smooth term by m. -/
def divide (m : ℝ) (hm : 0 < m) (δ : E) : Term O E (P/m) K where
  fn w := {
    val := fun x ↦ (p.fn w).val x / m + ⟪δ, x⟫
    grad := fun x ↦ m⁻¹ • (p.fn w).grad x + δ
    L := P/m
    lower := by
      intro x y
      rw [inner_add_left, real_inner_smul_left, inner_sub_right δ]
      field_simp
      linarith only [(p.fn w).lower x y]
    upper := by
      intro x y
      rw [inner_add_left, real_inner_smul_left, inner_sub_right δ]
      have h := (p.fn w).upper x y
      rw [p.level] at h
      field_simp
      linarith only [h] }
  level _ := rfl
  pos := div_nonneg p.pos hm.le
  fee := p.fee
  read z := (p.read z).map (fun v ↦ m⁻¹ • v + δ)

/-- Add the public unit quadratic before dividing by the outer regularizer. -/
def ridge : Term O E (1+P) K where
  fn w := {
    val := fun x ↦ (p.fn w).val x + ‖x‖^2 / 2
    grad := fun x ↦ x + (p.fn w).grad x
    L := 1+P
    lower := by
      intro x y
      rw [inner_add_left, inner_sub_right x, real_inner_self_eq_norm_sq]
      have h := sq_nonneg ‖x-y‖
      rw [norm_sub_sq_real] at h
      linarith only [h, (p.fn w).lower x y]
    upper := by
      intro x y
      rw [inner_add_left, inner_sub_right x, real_inner_self_eq_norm_sq]
      have h := (p.fn w).upper x y
      rw [p.level, norm_sub_rev y x, norm_sub_sq_real] at h
      rw [norm_sub_rev y x, norm_sub_sq_real]
      linarith only [h] }
  level _ := rfl
  pos := add_nonneg one_pos.le p.pos
  fee := p.fee
  read z := (p.read z).map (z + ·)

theorem iteration (B : ℝ) (u : E) (k : ℕ) :
    Read O (scale k K) (fun w ↦ singleIterate (p.fn w) B u k) := by
  induction k with
  | zero =>
    have he : scale (↑(0:ℕ)) K = 0 := by ext; simp [scale]
    rw [he]
    exact Read.const O (u,u)
  | succ k ih =>
    have he : scale (↑(k+1:ℕ)) K = scale k K + K := by ext; simp [scale, add_mul]
    rw [he]
    apply Gets.bind ih
    intro v
    let i := (k+1 : ℝ)
    let A := mass (k+1)
    let b := A⁻¹ • ((A-i) • v.1 + i • v.2)
    apply Gets.map (p.read b) (fun g ↦
      let y := (1+B)⁻¹ • (B • b - g)
      (y, v.2 - (2*B)⁻¹ • (i • (y+g))))
    intro w g hg hv
    subst g
    subst v
    rfl

theorem halve : Halves O (scale (H₁ * weight P) K) fun w x ↦ x + (p.fn w).grad x := by
  intro u
  let B := 64 * (weight P)^2
  have hn := weight_one p.pos
  have hB : 0 < B := by unfold B; exact mul_pos (by norm_num) (pow_pos (by linarith) _)
  apply Gets.weaken (b := scale (steps (weight P)) K)
  · apply Gets.map (p.iteration B u (steps (weight P))) Prod.fst
    intro w v hv r hr
    subst v
    apply single_contraction _ _ _ (eq_neg_of_add_eq_zero_left hr) hB
    · rw [p.level]
      unfold B weight
      rw [Real.sq_sqrt (by linarith [p.pos] : 0 ≤ 1 + P)]
      linarith
    · exact Nat.le_ceil _
  · intro a
    exact mul_le_mul_of_nonneg_right (one_function p.pos) (p.fee a)

end Term
end Saddle.Oracle
