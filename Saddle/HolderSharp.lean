import Saddle.HolderModel

/-! # Exact scalar maximum from Appendix D.1 -/
noncomputable section
namespace Saddle.Holder
open Real

def peak (v H L : ℝ) := (H/L) ^ (1 / (1-v))
def loss (v H L x : ℝ) := H / (1+v) * x ^ (1+v) - L/2*x^2
def valueAtPeak (v H L : ℝ) :=
  (1-v) / (2*(1+v)) * H ^ (2/(1-v)) * L ^ (-(1+v)/(1-v))

variable {v H L δ : ℝ}

theorem peak_value (hv : v < 1) (hh : 0 ≤ H) (hl : 0 < L) :
    L * peak v H L ^ 2 = H ^ (2/(1-v)) * L ^ (-(1+v)/(1-v)) := by
  have ht := sub_pos.mpr hv
  rw [peak, ← Real.rpow_mul_natCast (div_nonneg hh hl.le)]
  push_cast
  rw [show 1 / (1-v) * 2 = 2/(1-v) by ring, Real.div_rpow hh hl.le, div_eq_mul_inv (_ ^ (2 / (1 - v))) (L ^ _),
    ← Real.rpow_neg hl.le, mul_left_comm, mul_comm L (L ^ _), ← Real.rpow_add_one hl.ne',
    show -(2/(1-v)) + 1 = -(1+v)/(1-v) by field_simp; ring]

theorem maximum (hv : 0 ≤ v) (hu : v < 1) (hh : 0 ≤ H) (hl : 0 < L) :
    loss v H L (peak v H L) = valueAtPeak v H L ∧
    ∀ x : ℝ, 0 ≤ x → loss v H L x ≤ valueAtPeak v H L := by
  let r := peak v H L
  have hr : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have ht := sub_pos.mpr hu
  have h1 : 0 < 1+v := by positivity
  have h : L * r ^ (1-v) = H := by
    unfold r peak
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ ht.ne', Real.rpow_one]
    field_simp
  have e : H * r ^ (1+v) = L*r^2 := by
    rw [← h,mul_assoc,← Real.rpow_add_of_nonneg hr ht.le h1.le,
      show 1-v+(1+v)=2 by ring,Real.rpow_two]
  rw [valueAtPeak,mul_assoc,← peak_value hu hh hl]
  change loss v H L r = (1-v)/(2*(1+v))*(L*r^2) ∧ _
  constructor
  · rw [loss,div_mul_eq_mul_div,e]
    field_simp
    ring
  intro x hx
  let a := (1+v)/2
  let b := (1-v)/2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a+b=1 := by unfold a b; ring
  have t := Real.geom_mean_le_arith_mean2_weighted ha hb (sq_nonneg x) (sq_nonneg r) hab
  rw [← Real.rpow_natCast_mul hx,← Real.rpow_natCast_mul hr] at t
  push_cast at t
  rw [show 2*a=1+v by unfold a; ring, show 2*b=1-v by unfold b; ring] at t
  have ta := mul_le_mul_of_nonneg_left t hl.le
  rw [mul_left_comm,h] at ta
  change loss v H L x ≤ (1-v)/(2*(1+v))*(L*r^2)
  unfold loss a b at *
  field_simp
  linarith


theorem scalar_threshold (hv : 0 ≤ v) (hu : v < 1) (hh : 0 ≤ H) (hl : 0 < L)
    (hd : 0 < δ) :
    (∀ x : ℝ, 0 ≤ x → loss v H L x ≤ δ) ↔ modelL v H δ ≤ L := by
  constructor
  · intro h
    have hg := h (peak v H L) (Real.rpow_nonneg (by positivity) _)
    rw [(maximum hv hu hh hl).1, valueAtPeak, neg_div, Real.rpow_neg hl.le,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm δ, ← div_le_iff₀ hd,
      mul_div_right_comm, div_div] at hg
    have hb : 0 < (1-v)/(1+v) := div_pos (by linarith) (by positivity)
    have h1 : 0 < 1-v := by linarith
    have hx := Real.rpow_le_rpow (by positivity) hg hb.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hh,
      ← Real.rpow_mul hl.le,
      show 2/(1-v) * ((1-v)/(1+v)) = 2/(1+v) by field_simp,
      show (1+v)/(1-v) * ((1-v)/(1+v)) = 1 by field_simp, Real.rpow_one] at hx
    exact hx
  · intro h x hx
    unfold loss
    linarith only [model_scalar hv hu.le hh hd hx, mul_le_mul_of_nonneg_right h (sq_nonneg x)]

end Saddle.Holder
