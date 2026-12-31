import Saddle.Lower
noncomputable section
namespace Saddle.Hard
open Real Saddle.Oracle
variable {ε : ℝ}

theorem restart_rate (he : 0 < ε) (hu : ε ≤ 1/2) :
    (Budgets.restarts ε : ℝ) ≤ 4 * log (1/ε) := by
  have ha := log_half he hu
  have hb := log_half (ε:=1/2) (by norm_num) le_rfl
  rw [show (1:ℝ)/(1/2) = 2 by norm_num] at hb
  have hl : 0 < log 2 := by linarith
  have hn : 0 ≤ log (1/ε) := by linarith
  have h : log (1/ε) / log 2 ≤ 2 * log (1/ε) := by
    rw [div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right hb hn]
  rw [Budgets.restarts,Real.logb]
  exact (Nat.ceil_lt_add_one (div_nonneg hn hl.le)).le.trans (by linarith)

theorem restart_compare (a b c : ℝ) (he : 0 < ε) (hu : ε ≤ 1/2)
    (h : ε = 1/2 ∨ 4 ≤ max (max a b) c) :
    (Budgets.restarts ε : ℝ) ≤ 2 * factor a b c ε := by
  rcases h with hh|hh
  · have hf := (factor_bounds a b c he hu).1
    rw [hh,Instance.restart_half,Nat.cast_one]
    rw [hh] at hf
    linarith
  · rw [factor,if_pos hh]
    linarith only [restart_rate he hu]

theorem cross_le (B : Shape) : B.Lxy / √(B.μx * B.μy) ≤ Full.complexity B := by
  let a := B.Lx/B.μx
  let b := B.Ly/B.μy
  let c := B.Lxy/√(B.μx*B.μy)
  have ha : 1 ≤ a := (one_le_div B.hx).mpr B.hLx
  have hb : 1 ≤ b := (one_le_div B.hy).mpr B.hLy
  have hc : 0 ≤ c := div_nonneg B.hxy (sqrt_nonneg _)
  change c ≤ √(a+b+c*√(a*b)+c^2)
  exact le_sqrt_of_sq_le (le_add_of_nonneg_left (add_nonneg
    (by linarith only [ha,hb]) (mul_nonneg hc (sqrt_nonneg _))))
end Saddle.Hard

