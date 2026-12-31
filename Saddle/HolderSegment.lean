import Saddle.Holder

/-!
# Exact upper model along a segment

A right Riemann sum differs from the left sum by a single mesh term.
This argument includes exponent zero and does not differentiate the selected subgradient.
-/

noncomputable section
namespace Saddle.Holder
open scoped RealInnerProductSpace
variable {v H : ℝ}

private theorem lower_increment {t h : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    (1 + v) * h * t ^ v ≤ (t + h) ^ (1 + v) - t ^ (1 + v) := by
  rcases hv.eq_or_lt with he | hv
  · rw [← he]
    simp
  rcases ht.eq_or_lt with he | ht
  · rw [← he, Real.zero_rpow hv.ne', Real.zero_rpow (by positivity)]
    simp
    positivity
  have hh' : -1 ≤ h / t := by linarith [div_nonneg hh ht.le]
  have hi := one_add_mul_self_le_rpow_one_add hh' (show 1 ≤ 1 + v by linarith)
  have he := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg ht.le (1 + v))
  rw [← Real.mul_rpow ht.le (by positivity), mul_add t 1, mul_one, mul_div_cancel₀ _ ht.ne',
    Real.rpow_one_add' ht.le (by positivity)] at he
  rw [Real.rpow_one_add' ht.le (by positivity)]
  have hid : t * t ^ v * (1 + (1 + v) * (h / t)) =
      t * t ^ v + (1 + v) * h * t ^ v := by
    field_simp
  rw [hid] at he
  linarith only [he]

private theorem mesh {F : ℝ → ℝ} {C : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ C)
    (step : ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → F (t + h) - F t ≤ C * h * (t + h) ^ v)
    {h : ℝ} (hh : 0 < h) (i : ℕ) :
    F (i * h) - F 0 ≤ C / (1 + v) * (i * h) ^ (1 + v) + C * h * (i * h) ^ v := by
  induction i with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_self]
    positivity
  | succ i ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    have hlo := mul_le_mul_of_nonneg_left
      (lower_increment hv (show 0 ≤ (i : ℝ) * h by positivity) hh.le)
      (show 0 ≤ C / (1 + v) by positivity)
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hlo
    linarith only [ih, hlo, step (i * h) h (by positivity) hh.le]

private theorem mesh_limit {F : ℝ → ℝ} {C : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ C)
    (step : ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → F (t + h) - F t ≤ C * h * (t + h) ^ v) :
    F 1 - F 0 ≤ C / (1 + v) := by
  by_contra! h
  let d := F 1 - F 0 - C / (1 + v)
  have hd : 0 < d := sub_pos.mpr h
  obtain ⟨i, hi⟩ := exists_nat_gt (C / d)
  have ip : 0 < (i : ℝ) := lt_of_le_of_lt (by positivity) hi
  have hm := mesh hv hc step (show 0 < 1 / (i : ℝ) by positivity) i
  rw [mul_one_div_cancel ip.ne', Real.one_rpow, Real.one_rpow, mul_one, mul_one,
    ← mul_div_assoc, mul_one] at hm
  have hlt : C / i < d := (div_lt_iff₀ ip).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp hi)
  exact (not_le_of_gt hlt) (by unfold d; linarith only [hm])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : E → ℝ} {s : E → E}

/-- The exact segment constant, including the endpoint exponents. -/
theorem Data.segment (d : Data p s v H) (x y : E) :
    p y ≤ p x + ⟪s x, y - x⟫ + H / (1 + v) * ‖y - x‖ ^ (1 + v) := by
  let z := y - x
  let F (t : ℝ) := p (x + t • z) - t * ⟪s x, z⟫
  let C := H * ‖z‖ ^ (1 + v)
  have hc : 0 ≤ C := mul_nonneg d.hn (by positivity)
  have step (t h : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ h) :
      F (t + h) - F t ≤ C * h * (t + h) ^ v := by
    let a := x + (t + h) • z
    have hu := d.lower a (x + t • z)
    have hdiff : x + t • z - a = -(h • z) := by unfold a; rw [add_smul]; abel
    rw [hdiff, inner_neg_right, real_inner_smul_right] at hu
    have hb := d.all_bound a x
    have hdist : ‖a - x‖ = (t + h) * ‖z‖ := by
      unfold a
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hdist, Real.mul_rpow (by positivity) (norm_nonneg _)] at hb
    have hip := (le_abs_self _).trans ((abs_real_inner_le_norm (s a - s x) z).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg z)))
    rw [inner_sub_left] at hip
    change p a - (t + h) * ⟪s x, z⟫ - (p (x + t • z) - t * ⟪s x, z⟫) ≤ _
    unfold C
    rw [Real.rpow_one_add' (norm_nonneg _) (by have := d.vn; positivity)]
    linarith only [hu, mul_le_mul_of_nonneg_left hip hh]
  have h := mesh_limit d.vn hc step
  unfold F C at h
  rw [one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, mul_div_right_comm,
    show x + z = y by unfold z; abel] at h
  change p y ≤ p x + ⟪s x, z⟫ + H / (1 + v) * ‖z‖ ^ (1 + v)
  linarith only [h]

end Saddle.Holder
