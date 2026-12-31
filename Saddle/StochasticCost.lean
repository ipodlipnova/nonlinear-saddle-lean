import Saddle.Restart
import Saddle.TraceUniform

/-! # Price of the scaled deterministic inner solve, Appendix D.3 -/
noncomputable section
namespace Saddle.Stochastic
open Real Budgets Oracle Finset

variable {X Y c n a b : ℝ}

theorem mixed_shift (hx : 0 ≤ X) (hy : X ≤ Y) (hc : 0 ≤ c) :
    √(c * √((1+X)*(1+Y))) ≤ √(c * √(X*Y)) + (c+1+2*√Y)/2 := by
  have hn := hx.trans hy
  have h : √((1+X)*(1+Y)) ≤ √(X*Y) + (1+2*√Y) := by
    apply (sqrt_le_left (by positivity)).mpr
    nlinarith only [Real.sq_sqrt (mul_nonneg hx hn), Real.sq_sqrt hn, hy, hn,
      sqrt_nonneg Y, sqrt_nonneg (X*Y), mul_nonneg (sqrt_nonneg (X*Y)) (sqrt_nonneg Y)]
  have he := mul_le_mul_of_nonneg_left h hc
  apply (sqrt_le_left (by positivity)).mpr
  nlinarith only [he, Real.sq_sqrt (show 0 ≤ c * √(X*Y) by positivity),
    sq_nonneg (c-(1+2*√Y)),
    mul_nonneg (sqrt_nonneg (c * √(X*Y))) (show 0 ≤ c+1+2*√Y by positivity)]

theorem scaled_target (hx : 0 ≤ X) (hy : X ≤ Y) (hc : 0 ≤ c) (hn : 1 ≤ n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 3) (hb' : n*b ≤ 1/8) :
    n * target (a^2*(1+X)) (b^2*(1+Y)) (a*b*c) ≤
    4*n*√(1+X) + 2*target X Y c := by
  have hn' : 0 ≤ n := by linarith
  have hy' := hx.trans hy
  have hu : √(1+Y) ≤ 1 + √Y := (sqrt_le_left (by positivity)).mpr
    (by nlinarith [Real.sq_sqrt hy', sqrt_nonneg Y])
  have hm : √(max (a^2*(1+X)) (b^2*(1+Y))) ≤ a*√(1+X) + b*√(1+Y) := by
    rcases le_total (a^2*(1+X)) (b^2*(1+Y)) with he|he
    · rw [max_eq_right he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
      exact le_add_of_nonneg_right (by positivity)
  have he : √(a*b*c*√(a^2*(1+X)*(b^2*(1+Y)))) = a*b*√(c*√((1+X)*(1+Y))) := by
    rw [show a^2*(1+X)*(b^2*(1+Y)) = (a*b)^2*((1+X)*(1+Y)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ a*b),
      show a*b*c*(a*b*√((1+X)*(1+Y))) = (a*b)^2*(c*√((1+X)*(1+Y))) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ a*b)]
  have hnb : n*(a*b) ≤ 3/8 := by nlinarith [mul_le_mul_of_nonneg_left ha' (mul_nonneg hn' hb)]
  unfold target
  rw [max_eq_right hy, he]
  linarith only [mul_le_mul_of_nonneg_left hm hn',
    mul_le_mul_of_nonneg_left ha' (show 0 ≤ n*√(1+X) by positivity),
    mul_le_mul_of_nonneg_right hb' (sqrt_nonneg (1+Y)), hu,
    mul_le_mul_of_nonneg_right hnb hc,
    mul_le_mul_of_nonneg_right hnb (sqrt_nonneg (c * √((1+X)*(1+Y)))),
    mixed_shift hx hy hc, le_mul_of_one_le_right hn' (one_le_sqrt.mpr (by linarith : 1 ≤ 1+X)),
    sqrt_nonneg Y, hc, sqrt_nonneg (c * √(X*Y))]


/-- The ceiling schedule covers the two scaled diagonal constants and the mixed one. -/
theorem metric_target {A : ℝ} (hx : 0 ≤ X) (hy : X ≤ Y) (hc : 0 ≤ c)
    (hn : 1 ≤ n) (_ha : 0 < A) (hu : A ≤ 9 * (64 * n ^ 2)) :
    let a := kx A (64*n^2)
    let b := ky (64*n^2)
    n * target (a^2*(1+X)) (b^2*(1+Y)) (a*b*c) ≤
    4*n*√(1+X) + 2*target X Y c := by
  intro a b
  have hn' : 0 < n := by linarith
  apply scaled_target hx hy hc hn (sqrt_nonneg _) (sqrt_nonneg _)
  · apply (sqrt_le_left (by norm_num : (0:ℝ) ≤ 3)).mpr
    rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [← le_div_iff₀' hn']
    apply (sqrt_le_left (by positivity)).mpr
    apply le_of_eq
    field_simp
    ring

def allowance (X Y c n : ℝ) :=
  237 * factor 4 * (4*n*√(1+X) + 2*target X Y c) / n + 2

def constant : ℝ := 33000 * factor 4

theorem allowance_stage (hx : 0 ≤ X) (hc : 0 ≤ c) (hn : 1 ≤ n) :
    (steps n : ℝ) * allowance X Y c n ≤ constant * (n * √(1+X) + target X Y c) := by
  have h := factor_one 4
  have h' : 0 < factor 4 := by linarith
  have hn' : 0 < n := by linarith
  have ht : 0 ≤ target X Y c := by unfold target; positivity
  have hw : n ≤ factor 4 * (n * √(1+X)) :=
    (le_mul_of_one_le_right hn'.le (one_le_sqrt.mpr (by linarith : 1 ≤ 1+X))).trans
      (le_mul_of_one_le_left (by positivity) h)
  refine (mul_le_mul_of_nonneg_right (step_count hn).2
    (by unfold allowance; positivity : 0 ≤ allowance X Y c n)).trans ?_
  unfold constant allowance
  rw [mul_add, mul_assoc (33:ℝ), mul_div_cancel₀ _ hn'.ne']
  linarith only [hw, hn', mul_nonneg h'.le ht]

def couplingCost (p q : TermData) (X Y c R : ℝ) (S : ℕ) :=
  ∑ s ∈ range S, (steps (nScale p q (rad R s)) : ℝ) *
    allowance X Y c (nScale p q (rad R s))

theorem coupling_sum (p q : TermData) (hx : 0 ≤ X) (hc : 0 ≤ c) (R : ℝ) (S : ℕ) :
    couplingCost p q X Y c R S ≤
    constant * (work p q R S * √(1+X) + S * target X Y c) := by
  unfold couplingCost work
  refine (sum_le_sum (s := range S) (fun s _ ↦
    allowance_stage (Y := Y) hx hc (nScale_one p q (rad R s)))).trans_eq ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]

end Saddle.Stochastic
