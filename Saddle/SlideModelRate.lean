import Saddle.SlideModelEstimate

/-!
# Corollary K.6, including degenerate levels

The radius argument of `k5` is the actual expected squared distance. Only its
upper bound enters the deterministic tuning parameters.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Real

variable {R A M r t : ℝ} {i : ℕ}

private theorem holder_width (p : TermData) (hr : 0 < R) (ha : 0 < A) (i : ℕ) :
    A * p.H / (1 + p.v) * width R A i ^ (1 + p.v) =
      (2 : ℝ) ^ ((i : ℝ) * (1 + p.v)) * p.H * R ^ ((1 + p.v) / 2) /
      ((1 + p.v) * A ^ ((1 + 3 * p.v) / 2)) := by
  have he : A * √A = A ^ (1 + (1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_one_add' ha.le (by positivity)]
  have hv := p.vn
  unfold width
  rw [he, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, ← Real.rpow_mul ha.le,
    show 1 / 2 * (1 + p.v) = (1 + p.v) / 2 by ring,
    show (1 + 1 / 2) * (1 + p.v) = 1 + (1 + 3 * p.v) / 2 by ring,
    Real.rpow_one_add' ha.le (by positivity)]
  field_simp

private theorem noise_balance (p : TermData) (ht : 0 < t) :
    t ^ 2 * penalty p t = √p.V * t ∧ p.V / penalty p t = √p.V * t := by
  unfold penalty
  constructor
  · field_simp
  rcases p.var.eq_or_lt with hv | hv
  · simp [← hv]
  have hpos := Real.sqrt_pos.mpr hv
  field_simp
  rw [Real.sq_sqrt p.var]

private theorem tangency (p : TermData) (ht : 0 < t) :
    t ^ 2 * slope p t / 2 + tolerance p t = p.H / (1 + p.v) * t ^ (1 + p.v) := by
  have he : t ^ 2 = t ^ (1 - p.v) * t ^ (1 + p.v) := by
    rw [← Real.rpow_add ht, show 1 - p.v + (1 + p.v) = 2 by ring, Real.rpow_two]
  have hv := p.vn
  unfold slope tolerance
  rw [he]
  field_simp
  ring

/-- At the radius bound, substitution of (97) gives the *exact* summand of (98). -/
theorem k5_eq_k6 (p : TermData) (M : ℝ) (hr : 0 < R) (ha : 0 < A) (hi : 1 ≤ i) :
    let t := width R A i
    k5 (slope p t) (penalty p t) M p.V (tolerance p t) R A i = k6 p M R A i := by
  intro t
  have ht := width_pos hr ha i
  have hc : (2 : ℝ) ^ (2 * i - 1) * R / A ^ 2 = A * t ^ 2 / 2 := by
    unfold t
    rw [width_sq hr ha hi]
    field_simp
  obtain ⟨hb, hv⟩ := noise_balance p ht
  have hw : A * (√p.V * t) = (2 : ℝ) ^ i * √p.V * √R / √A := by
    unfold t width
    field_simp
  have hd := tangency p ht
  change t ^ 2 * slope p t / 2 + tolerance p t = p.H / (1 + p.v) * t ^ (1 + p.v) at hd
  change t ^ 2 * penalty p t = √p.V * t at hb
  change p.V / penalty p t = √p.V * t at hv
  unfold k5 k6
  rw [← holder_width p hr ha i, ← hw]
  change _ = A * p.H / (1 + p.v) * t ^ (1 + p.v) + _ + _
  rw [mul_div_assoc A p.H (1 + p.v), mul_assoc A (p.H / (1 + p.v)), ← hd]
  have he : p.V * A / (2 * penalty p t) = A / 2 * (√p.V * t) := by
    rw [← hv, div_eq_mul_inv, mul_inv]
    ring
  rw [he, add_mul, show (2 : ℝ) ^ (2 * i - 1) * (slope p t + penalty p t) / A ^ 2 * R =
    ((2 : ℝ) ^ (2 * i - 1) * R / A ^ 2) * (slope p t + penalty p t) by ring, hc]
  rw [← hb]
  ring

/-- From the unoptimized expected gap bound (95) to the optimized one (98). -/
theorem k5_le_k6 (p : TermData) (hm : 0 ≤ M) (hr : 0 < R) (ha : 0 < A)
    (hi : 1 ≤ i) (hinit : r ≤ R) :
    let t := width R A i
    k5 (slope p t) (penalty p t) M p.V (tolerance p t) r A i ≤ k6 p M R A i := by
  intro t
  refine le_trans ?_ (k5_eq_k6 p M hr ha hi).le
  have hs : 0 ≤ slope p t := slope_nn p (width_pos hr ha i)
  have hn : 0 ≤ penalty p t := penalty_nn p (width_pos hr ha i)
  unfold k5
  gcongr

end Saddle.Stochastic.Sliding
