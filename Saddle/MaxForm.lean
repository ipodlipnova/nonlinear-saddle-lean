import Saddle.Minimax

/-!
The maximum in Table 1 and equation (2.3) of the manuscript.
The rescaling identity is algebraic. The minimax statement follows from
Saddle.PaperCheck.sharp and uses the same oracle and accuracy criteria.
-/
noncomputable section
namespace Saddle.PaperCheck
open Saddle Saddle.Oracle Saddle.Oracle.Trace Saddle.Oracle.Trace.Finite
open Saddle.Hard Saddle.Hard.Sample Saddle.Energy Real

def maxForm (a b c : ℝ) : ℝ := √(a+b+max (c*√(a*b)) (c^2))

theorem max_compare {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    maxForm a b c ≤ Comparison.full a b c ∧
    Comparison.full a b c ≤ √2 * maxForm a b c := by
  unfold maxForm Comparison.full
  have ht := mul_nonneg hc (sqrt_nonneg (a*b))
  have hs := sq_nonneg c
  constructor
  · apply sqrt_le_sqrt
    rw [add_assoc (a+b)]
    exact add_le_add_right (max_le (le_add_of_nonneg_right hs) (le_add_of_nonneg_left ht)) _
  · rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply sqrt_le_sqrt
    linarith only [ha,hb,le_max_left (c*√(a*b)) (c^2),le_max_right (c*√(a*b)) (c^2)]

def rescaled (B : Shape) :=
  maxForm (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy))

theorem block_identity (B : Shape) :
    max (√(B.Lx*B.Ly)) B.Lxy * B.Lxy / (B.μx*B.μy) =
      max (B.Lxy / √(B.μx*B.μy) * √((B.Lx/B.μx)*(B.Ly/B.μy)))
          ((B.Lxy / √(B.μx*B.μy))^2) := by
  have h := mul_pos B.hx B.hy
  have hxy := B.hxy
  have hx := B.hx.trans_le B.hLx
  have hy := B.hy.trans_le B.hLy
  have hm : B.Lxy / √(B.μx*B.μy) * √((B.Lx/B.μx)*(B.Ly/B.μy)) =
      √(B.Lx*B.Ly) * B.Lxy / (B.μx*B.μy) := by
    rw [div_mul_div_comm, sqrt_div (mul_pos hx hy).le, div_mul_div_comm,
        ← sq, sq_sqrt h.le, mul_comm B.Lxy]
  have hq : (B.Lxy / √(B.μx*B.μy))^2 = B.Lxy * B.Lxy / (B.μx*B.μy) := by
    rw [div_pow, sq_sqrt h.le, sq]
  rw [hm,hq]
  rcases le_total (√(B.Lx*B.Ly)) B.Lxy with h1|h1
  · rw [max_eq_right h1, max_eq_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hxy) h.le)]
  · rw [max_eq_left h1, max_eq_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hxy) h.le)]

theorem sharp_max :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (B.Lx/B.μx) (B.Ly/B.μy)) (B.Lxy / √(B.μx*B.μy))) →
    ∀ (g : Target) (values cap det : Bool),
      ((Budgets.restarts ε : ℝ) * rescaled B) / K ≤ minimax B ε g values cap det ∧
      minimax B ε g values cap det ≤
        (Budgets.restarts ε : ℝ) * (12 * Budgets.factor 4 * (√2 * rescaled B)) := by
  obtain ⟨K,hK,hs⟩ := sharp
  refine ⟨K,hK,fun B ε he hu hreg g values cap det ↦ ?_⟩
  obtain ⟨hl,hr⟩ := hs B ε he hu hreg g values cap det
  have hm : rescaled B ≤ Full.complexity B ∧ Full.complexity B ≤ √2 * rescaled B :=
    max_compare (div_pos (B.hx.trans_le B.hLx) B.hx).le
      (div_pos (B.hy.trans_le B.hLy) B.hy).le (div_nonneg B.hxy (sqrt_nonneg _))
  have h₀ : 0 ≤ Budgets.factor 4 := le_trans zero_le_one (Budgets.factor_one 4)
  exact ⟨le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm.1 (Nat.cast_nonneg _)) hK.le) hl,
    hr.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm.2 (by positivity)) (Nat.cast_nonneg _))⟩

end Saddle.PaperCheck
