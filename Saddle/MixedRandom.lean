import Saddle.SeedCost

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

open Saddle.Hard.Axis
open scoped ENNReal
def C₀ (C : ℝ) := 3*(40000*(100*C))
def C₁ (C : ℝ) := 3*(3*C)

variable {C n : ℝ} {r : ℕ} {B : Shape}

theorem hard_design (hC : Bounds C) (hn : 16 ≤ n) (hr : 2 ≤ r)
    {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 1 ≤ n*x/y) (ht : 1 ≤ n*y/x)
    (hu : C₀ C*(n*x/y)*r^2 ≤ B.Lx/B.μx)
    (hv : C₀ C*(n*y/x)*r^2 ≤ B.Ly/B.μy)
    (hw : C₁ C*n ≤ B.Lxy/√(B.μx*B.μy))
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ d : ℕ, Nonempty (Distribution d (Chain.budget n ε r) B ε) := by
  let D : Design := ⟨r,blocks n ε,n,C,hr,hn,hC⟩
  obtain ⟨_,d,⟨F⟩⟩ := built D hx hy hs ht he he' rfl
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC.one
  have hp : 0 < n := by linarith
  refine ⟨d,⟨F.transport ?_ ?_ ?_ ?_⟩⟩
  · simpa only [Design.diag,Design.M,C₀,D,mul_assoc] using hu
  · simpa only [Design.diag,Design.M,C₀,D,mul_assoc] using hv
  · simpa only [Design.mix,C₁,D,mul_assoc] using hw
  · unfold Design.mix;dsimp [D];positivity

/-- Tuned when the genuinely mixed term is larger than both elementary terms.
No sampling or regularity hypotheses on a hard family. -/
theorem mixed_random : ∃ K : ℝ, 1 ≤ K ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let a := B.Lx/B.μx
    let b := B.Ly/B.μy
    let c := B.Lxy/√(B.μx*B.μy)
    c*√(a*b) ≤ K^2*max (max a b) (c^2) ∨
    ∃ T d : ℕ, √(c*√(a*b))*log (1/ε) ≤ K*((T:ℝ)+1) ∧ Nonempty (Distribution d T B ε) := by
  obtain ⟨C,hC⟩ := exists_bounds
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hC.one
  have h0 : 0 < C₀ C := by unfold C₀;positivity
  have h1 : 0 < C₁ C := by unfold C₁;positivity
  let K := 1+16*C₁ C+4*C₀ C/C₁ C+8*√(8*C₀ C*C₁ C)
  have hk : 1 ≤ K := by
    unfold K
    have := div_pos h0 h1
    have ht : 0 < 4*C₀ C/C₁ C := by positivity
    linarith [sqrt_nonneg (8*C₀ C*C₁ C)]
  refine ⟨K,hk,?_⟩
  intro B ε he he' a b c
  have ha : 1 ≤ a := (one_le_div B.hx).mpr B.hLx
  have hb : 1 ≤ b := (one_le_div B.hy).mpr B.hLy
  have hc : 0 ≤ c := div_nonneg B.hxy (sqrt_nonneg _)
  have hs : max a b*min a b = a*b := max_mul_min a b
  have hmin : 0 < min a b := by rw [lt_min_iff];constructor <;> linarith
  have ht : 0 < 4*C₀ C/C₁ C := by positivity
  have hl : 16*C₁ C ≤ K^2 ∧ 4*C₀ C/C₁ C ≤ K^2 ∧ 8*√(8*C₀ C*C₁ C) ≤ K := by
    have hu : K ≤ K^2 := by nlinarith
    unfold K at *
    refine ⟨?_,?_,?_⟩ <;> linarith [sqrt_nonneg (8*C₀ C*C₁ C)]
  have hw := tune hmin (show min a b ≤ max a b from min_le_max) hc h0 h1
  rw [hs] at hw
  rcases hw with h|h|⟨n,r,θ,hn,hr,hθ,hθ',hA,hB,hC',hz⟩
  · exact Or.inl (h.trans (mul_le_mul hl.1 (le_max_left _ _)
      (zero_le_one.trans (ha.trans (le_max_left _ _))) (sq_nonneg _)))
  · exact Or.inl (h.trans (mul_le_mul hl.2.1 (le_max_right _ _) (sq_nonneg _) (sq_nonneg _)))
  right
  have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ (n:ℝ)*θ/1 := by nlinarith
  have hy : 1 ≤ (n:ℝ)*1/θ := by simpa using (one_le_div (by linarith : 0 < θ)).mpr hθ'
  have hu : C₀ C*(n*θ/1)*r^2 ≤ max a b := by rwa [div_one,← mul_assoc]
  have hv : C₀ C*(n*1/θ)*r^2 ≤ min a b := by rwa [mul_one,← mul_div_assoc,div_mul_eq_mul_div]
  have hexx : ∃ d, Nonempty (Distribution d (Chain.budget n ε r) B ε) := by
    rcases le_total b a with h|h
    · rw [max_eq_left h] at hu
      rw [min_eq_right h] at hv
      exact hard_design hC hn' hr hθ le_rfl hx hy hu hv hC' he he'
    · rw [max_eq_right h] at hu
      rw [min_eq_left h] at hv
      exact hard_design hC hn' hr le_rfl hθ hy hx hv hu hC' he he'
  obtain ⟨d,hd⟩ := hexx
  refine ⟨_,d,?_,hd⟩
  have hlog : 0 ≤ log (1/ε) := by linarith [log_half he he']
  have hu' := sqrt_le_sqrt hz
  rw [sqrt_mul (by positivity : 0 ≤ 8*C₀ C*C₁ C),sqrt_sq (by positivity)] at hu'
  apply (mul_le_mul_of_nonneg_right hu' hlog).trans
  rw [mul_assoc]
  have hu'' := Chain.budget_lower hn' he he' r
  exact (mul_le_mul_of_nonneg_left (show (n:ℝ)*r*log (1/ε) ≤ 8*((Chain.budget n ε r : ℝ)+1)
    by linarith) (sqrt_nonneg _)).trans (by
      rw [← mul_assoc,mul_comm _ (8:ℝ)]
      exact mul_le_mul_of_nonneg_right hl.2.2 (by positivity))
end Sample
end Saddle.Hard
