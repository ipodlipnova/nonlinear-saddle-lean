import Saddle.SlidePair

/-!
# A stochastic recursive sliding node

The affine averaging scale is s. The error e is the error at the current
query, and y may depend on this error as well as future observations. Only
the vector u - x multiplying the centered term is predictable.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open scoped RealInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private theorem noise_young {τ : ℝ} (ht : 0 ≤ τ) (e z : X) (hz : τ = 0 → e = 0) :
    -⟪e,z⟫ ≤ τ / 2 * ‖z‖ ^ 2 + ‖e‖ ^ 2 / (2 * τ) := by
  rcases ht.eq_or_lt with hh | hh
  · simp [hz hh.symm, ← hh]
  have h := (neg_le_abs _).trans (abs_real_inner_le_norm e z)
  refine h.trans ?_
  field_simp
  nlinarith only [sq_nonneg (τ * ‖z‖ - ‖e‖)]

/-- K.2 and K.3 after multiplication by the affine scale. -/
theorem Pair.model (p : Pair X) {s : ℝ} (hs : 0 < s) (o x y u e : X) (hz : p.τ = 0 → e = 0) :
    p.f (aff s o y) - p.f (aff s o u) ≤
      s * ⟪p.g (aff s o x) + e, y-u⟫ + (p.L+p.τ) / 2 * s^2 * ‖y-x‖^2 +
      p.d + ‖e‖^2 / (2*p.τ) + s * ⟪e,u-x⟫ := by
  have a := p.upper (aff s o y) (aff s o x)
  have b := p.lower (aff s o u) (aff s o x)
  have c := noise_young p.ht e (s • (y-x)) hz
  have h (z : X) : aff s o z - aff s o x = s • (z-x) := by unfold aff; module
  simp only [h, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    inner_sub_right] at a b c
  rw [inner_add_left, inner_sub_right, inner_sub_right, inner_sub_right]
  linarith only [a,b,c]

def correct (p : Pair X) (η : ℝ) (x y : X) : X := y + η⁻¹ • (p.Q x - p.Q y)

/-- The extra-gradient correction is an explicit vector operation in full space. -/
theorem Pair.correct_bound (p : Pair X) {η l : ℝ} (hl : 0 ≤ l) (hη : 0 < η)
    (hb : l + p.M ≤ η) (x y u : X) :
    ⟪p.Q u - p.Q x - η • (y-x),y-u⟫ + l/2 * ‖y-x‖^2 ≤
      η/2 * (‖x-u‖^2 - ‖correct p η x y-u‖^2) := by
  let z := correct p η x y
  have hd : η • (z-y) = p.Q x - p.Q y := by
    unfold z correct
    rw [add_sub_cancel_left, smul_inv_smul₀ hη.ne']
  have h1 : η * ‖z-y‖^2 ≤ (η-l) * ‖y-x‖^2 := by
    have hc : η * ‖z-y‖ ≤ p.M * ‖y-x‖ := by
      have h := p.lip x y
      rw [← hd, norm_smul, Real.norm_eq_abs, abs_of_pos hη, norm_sub_rev x y] at h
      exact h
    have hp : ‖z-y‖ ≤ ‖y-x‖ := (mul_le_mul_iff_right₀ hη).mp
      (hc.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    rw [pow_two, pow_two, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul (hc.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
      hp (norm_nonneg _) (mul_nonneg (by linarith [p.hm]) (norm_nonneg _))
  have h2 := congrArg (fun t ↦ ⟪t,y-u⟫) hd
  simp only [real_inner_smul_left, inner_sub_left] at h2
  have h3 := p.monotone y u
  rw [inner_sub_left] at h3
  have h4 : ‖z-u‖^2 = ‖z-y‖^2 + 2*⟪z-y,y-u⟫ + ‖y-u‖^2 := by
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  have h5 : ‖x-u‖^2 = ‖y-x‖^2 - 2*⟪y-x,y-u⟫ + ‖y-u‖^2 := by
    rw [← norm_sub_sq_real, show y-x-(y-u) = u-x by module, norm_sub_rev]
  rw [← show z = correct p η x y from rfl, h4, h5, inner_sub_left, inner_sub_left,
    real_inner_smul_left]
  simp only [inner_sub_left]
  linarith only [h1,h2,h3]

def push (p : Pair X) (s η : ℝ) (o a x e : X) :=
  a + (p.g (aff s o x) + e) + p.Q x - η • x

/-- The gap at the current level is bounded by the gap of the actual
linearized subproblem plus a telescoping energy and the sample-dependent terms. -/
theorem descend (p : Pair X) (ps : List (Pair X)) {s η : ℝ} (hs : 0 < s)
    (hη : 0 < η) (hb : s * (p.L + p.τ) + p.M ≤ η)
    (H : ℝ) (o a x y u e : X) (hz : p.τ = 0 → e = 0) :
    gap (p :: ps) s H o a u y ≤
      gap ps s (H+η) o (push p s η o a x e) u y +
      s * η/2 * (‖x-u‖^2 - ‖correct p η x y-u‖^2) +
      (p.d + ‖e‖^2 / (2*p.τ) + s * ⟪e,u-x⟫) := by
  have hh := p.model hs o x y u e hz
  have hq := mul_le_mul_of_nonneg_left
    (p.correct_bound (mul_nonneg hs.le (add_nonneg p.hL p.ht)) hη hb x y u) hs.le
  simp only [gap, funcs, ops, push, pref, inner_add_left, inner_sub_left, real_inner_smul_left]
  simp only [inner_sub_left, real_inner_smul_left] at hq
  rw [inner_add_left] at hh
  linarith only [hh,hq]

end Saddle.Stochastic.Sliding
