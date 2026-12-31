import Saddle.SlideModel

/-!
# Hölder cost in the optimized sliding bound

The same parameterization gives a valid model in the affine and Lipschitz
endpoints, with no division by a vanishing model tolerance.
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
open Real Holder
open scoped RealInnerProductSpace
variable {R A M t : ℝ} {i : ℕ}

theorem width_sq (hr : 0 < R) (ha : 0 < A) (hi : 1 ≤ i) :
    width R A i ^ 2 = 2 * (2 : ℝ) ^ (2 * i - 1) * R / A ^ 3 := by
  have he : ((2 : ℝ) ^ i) ^ 2 = 2 * (2 : ℝ) ^ (2 * i - 1) := by
    rw [← pow_mul, mul_comm i 2, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * i)]
  rw [width, div_pow, mul_pow, he, mul_pow, sq_sqrt hr.le, sq_sqrt ha.le]
  ring

/-- Rewriting the optimal deterministic tolerance in (97). -/
theorem tolerance_formula (p : TermData) (hr : 0 < R) (ha : 0 < A) (hi : 1 ≤ i) :
    let a := (1 - p.v) / (1 + p.v)
    let K := (a / 2) ^ a * p.H ^ (2 / (1 + p.v))
    tolerance p (width R A i) =
      (a * (2 : ℝ) ^ (2 * i - 1) * K * R / A ^ 3) ^ ((1 + p.v) / 2) := by
  intro a K
  have hv := p.vn
  have hh := p.hn
  have hv' := sub_nonneg.mpr p.vu
  have ha' : 0 ≤ a := by unfold a; positivity
  have ha2 : 0 ≤ a / 2 := by positivity
  have ht := width_pos hr ha i
  have he : a * (2 : ℝ) ^ (2 * i - 1) * K * R / A ^ 3 =
      (a / 2) ^ (1 + a) * p.H ^ (2 / (1 + p.v)) * width R A i ^ (2 : ℝ) := by
    rw [Real.rpow_two, width_sq hr ha hi, Real.rpow_one_add' ha2 (by positivity)]
    unfold K
    ring
  have h1 : (1 + a) * ((1 + p.v) / 2) = 1 := by unfold a; field_simp; ring
  have h2 : 2 / (1 + p.v) * ((1 + p.v) / 2) = 1 := by field_simp
  rw [he, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha2,
    ← Real.rpow_mul hh, ← Real.rpow_mul ht.le, h1, h2, Real.rpow_one,
    Real.rpow_one, show 2 * ((1 + p.v) / 2) = 1 + p.v by ring]
  unfold tolerance a
  field_simp

theorem penalty_formula (p : TermData) (R A : ℝ) (i : ℕ) :
    penalty p (width R A i) = √p.V * (A * √A) / ((2 : ℝ) ^ i * √R) := by
  unfold penalty width
  rw [div_div_eq_mul_div]

/-- At the tangency length `t` the quadratic upper model meets the power model. -/
theorem optimized_model (p : TermData) (ht : 0 < t) {r : ℝ} (hr : 0 ≤ r) :
    p.H / (1 + p.v) * r ^ (1 + p.v) ≤
      slope p t / 2 * r ^ 2 + tolerance p t := by
  let a := (1 + p.v) / 2
  let b := (1 - p.v) / 2
  have hv := p.vn
  have hw := sub_nonneg.mpr p.vu
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have h := Real.geom_mean_le_arith_mean2_weighted ha hb
    (sq_nonneg r) (sq_nonneg t) (by unfold a b; ring)
  have he : (r ^ 2) ^ a = r ^ (1 + p.v) := by
    rw [← Real.rpow_natCast_mul hr]
    congr 1
    unfold a
    push_cast
    ring
  have hf : (t ^ 2) ^ b = t ^ (1 - p.v) := by
    rw [← Real.rpow_natCast_mul ht.le]
    congr 1
    unfold b
    push_cast
    ring
  rw [he, hf] at h
  have hd : 0 < t ^ (1 - p.v) := by positivity
  have ht2 : t ^ (1 + p.v) * t ^ (1 - p.v) = t ^ 2 := by
    rw [← Real.rpow_add ht, show 1 + p.v + (1 - p.v) = 2 by ring, Real.rpow_two]
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul, mul_assoc (p.H / _), tolerance, mul_assoc _ (t ^ (1 + p.v)), ht2]
  refine (mul_le_mul_of_nonneg_left h (div_nonneg p.hn (by positivity))).trans_eq ?_
  unfold a b slope
  field_simp

theorem optimized_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {s : E → E} {p : TermData} (hf : Data f s p.v p.H)
    (ht : 0 < t) (x y : E) :
    f y ≤ f x + ⟪s x, y - x⟫ + slope p t / 2 * ‖y - x‖ ^ 2 + tolerance p t := by
  linarith only [hf.segment x y, optimized_model p ht (norm_nonneg (y - x))]

end Saddle.Stochastic.Sliding
