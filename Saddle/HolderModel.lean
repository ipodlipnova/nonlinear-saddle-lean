import Saddle.HolderSegment

/-!
# Inexact model and the precise threshold for the stage length

Weighted AM-GM yields the model directly, including zero Hölder constant.
The stage comparison is an equivalence also in the Lipschitz case.
-/
noncomputable section
namespace Saddle.Holder
open scoped RealInnerProductSpace
variable {v H R δ n : ℝ}

theorem size_nonneg (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ H) (hr : 0 < R) :
    0 ≤ size v H R := by
  have := sub_nonneg.mpr hv'
  unfold size
  positivity

theorem modelL_nonneg (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ H) (hd : 0 < δ) :
    0 ≤ modelL v H δ := by
  have := sub_nonneg.mpr hv'
  unfold modelL
  positivity

/-- Scalar form of the model error. -/
theorem model_scalar (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ H) (hd : 0 < δ)
    {r : ℝ} (hr : 0 ≤ r) :
    H / (1 + v) * r ^ (1 + v) ≤ modelL v H δ / 2 * r ^ 2 + δ := by
  rcases hv'.eq_or_lt with he | hv'
  · subst v
    rw [modelL_one, one_add_one_eq_two, Real.rpow_two]
    exact le_add_of_nonneg_right hd.le
  let c := (1 - v) / (2 * (1 + v) * δ)
  let a := (1 + v) / 2
  let b := (1 - v) / 2
  have h1 : 0 < 1 + v := by positivity
  have h2 := sub_pos.mpr hv'
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hl := modelL_nonneg hv hv'.le hh hd
  have he := Real.geom_mean_le_arith_mean2_weighted ha hb
    (mul_nonneg hl (sq_nonneg r)) (inv_nonneg.mpr hc.le)
    (by unfold a b; ring)
  have hc1 : modelL v H δ ^ a = c ^ b * H := by
    change (c ^ ((1 - v) / (1 + v)) * H ^ (2 / (1 + v))) ^ a = _
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc.le,
      ← Real.rpow_mul hh, show (1 - v) / (1 + v) * a = b by unfold a b; field_simp,
      show 2 / (1 + v) * a = 1 by unfold a; field_simp, Real.rpow_one]
  have hc2 : (r ^ 2) ^ a = r ^ (1 + v) := by
    rw [← Real.rpow_natCast_mul hr]
    congr 1
    unfold a
    push_cast
    ring
  have hc3 : b * c⁻¹ = (1 + v) * δ := by unfold b c; field_simp
  have hc4 : c ^ b * H * r ^ (1 + v) * (c ^ b)⁻¹ = H * r ^ (1 + v) := by
    have := Real.rpow_pos_of_pos hc b
    field_simp
  rw [Real.mul_rpow hl (sq_nonneg _), hc1, hc2, Real.inv_rpow hc.le, hc4, hc3] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ h1]
  unfold a at he
  linarith only [he]

/-- Equivalence in the one-stage proof, valid also at exponents zero and one. -/
theorem modelL_le_iff (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ H) (hr : 0 < R)
    (hn : 0 < n) :
    modelL v H (R / (400 * n)) ≤ n ^ 2 ↔ size v H R ≤ n := by
  let a := (1 - v) / (1 + v)
  let b := (1 + 3 * v) / (1 + v)
  let c := 200 * (1 - v) / (1 + v)
  have h1 : 0 < 1 + v := by positivity
  have h3 : 0 < 1 + 3 * v := by positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 ≤ c := by
    have := sub_nonneg.mpr hv'
    unfold c
    positivity
  have hsum : a + b = 2 := by unfold a b; field_simp; ring
  have hprod : theta v * b = a := by unfold theta b a; field_simp
  have ht : 2 / (1 + 3 * v) * b = 2 / (1 + v) := by unfold b; field_simp
  have he : modelL v H (R / (400 * n)) = n ^ a * size v H R ^ b := by
    have hid : (1 - v) / (2 * (1 + v) * (R / (400 * n))) = n * c / R := by
      unfold c
      field_simp
      ring
    unfold modelL size
    rw [hid]
    change (n * c / R) ^ a * H ^ (2 / (1 + v)) =
      n ^ a * (c ^ theta v * H ^ (2 / (1 + 3 * v)) / R ^ theta v) ^ b
    rw [Real.div_rpow (by positivity) hr.le, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hn.le hc, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hc, ← Real.rpow_mul hh, ← Real.rpow_mul hr.le, hprod, ht]
    ring
  have hn2 : n ^ 2 = n ^ a * n ^ b := by
    rw [← Real.rpow_add hn, hsum, Real.rpow_two]
  rw [he, hn2, mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hn a),
    Real.rpow_le_rpow_iff (size_nonneg hv hv' hh hr) hn.le hb]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : E → ℝ} {s : E → E}

theorem Data.model (d : Data p s v H) (hd : 0 < δ) (x y : E) :
    p y ≤ p x + ⟪s x, y - x⟫ + modelL v H δ / 2 * ‖y - x‖ ^ 2 + δ := by
  have h := model_scalar d.vn d.vu d.hn hd (norm_nonneg (y - x))
  linarith only [d.segment x y, h]

theorem Data.exact (d : Data p s 1 H) (x y : E) :
    p y ≤ p x + ⟪s x, y - x⟫ + H / 2 * ‖y - x‖ ^ 2 := by
  simpa only [one_add_one_eq_two, Real.rpow_two] using d.segment x y

theorem Data.stage (d : Data p s v H) (hr : 0 < R) (hn : 0 < n)
    (hs : size v H R ≤ n) (x y : E) :
    p y ≤ p x + ⟪s x, y - x⟫ + n ^ 2 / 2 * ‖y - x‖ ^ 2 + R / (400 * n) := by
  have h := (modelL_le_iff d.vn d.vu d.hn hr hn).mpr hs
  have hm := d.model (show 0 < R / (400 * n) by positivity) x y
  linarith only [hm, mul_le_mul_of_nonneg_right h (sq_nonneg ‖y - x‖)]

end Saddle.Holder
