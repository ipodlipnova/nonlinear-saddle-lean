import Saddle.Range

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

/-- The full randomized rate for c ≤ sqrt(ab). The switch to the smaller
mixed parameter prevents the elementary c² branch of the tuning lemma. -/
theorem random_range :
    ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
      zval B ≤ √(xval B*yval B) →
      ∃ T d : ℕ, Full.complexity B * multiplier B ε ≤ L*((T:ℝ)+1) ∧
        Nonempty (Distribution d T B ε) := by
  obtain ⟨K,hK,h⟩ := mixed_random
  let L := 2*K^2
  have hp := zero_lt_one.trans_le hK
  have hL : 1 ≤ L := by unfold L;nlinarith
  have hL' := zero_lt_one.trans_le hL
  refine ⟨2*L*512+4*L*K,by positivity,?_⟩
  intro B ε he hu hc
  obtain ⟨ha,hb,hc',hd,hs⟩ := basic B
  let D := scaleD B
  let s := √(xval B*yval B)
  let c := zval B
  have hd' : 0 < D := zero_lt_one.trans_le hd
  by_cases ht : c*s ≤ L^2*D
  · obtain ⟨T,d,hb',hD⟩ := charged B he hu (hc.trans hs) (by positivity) (comparison B hc hL ht)
    refine ⟨T,d,hb'.trans ?_,hD⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hc0 : 0 < c := by
    rcases hc'.eq_or_lt with hz|hz
    · change 0 = c at hz
      exact False.elim (ht (by rw [← hz,zero_mul];positivity))
    · exact hz
  let q := c/L
  have hq : 0 < q := by unfold q;positivity
  have hq' : L*q = c := mul_div_cancel₀ _ hL'.ne'
  let t := B.Lxy/L
  have ht0 : 0 ≤ t := div_nonneg B.hxy hL'.le
  have htb : t ≤ B.Lxy := div_le_self B.hxy hL
  have hqv : zval (lax B t ht0) = q := by
    change B.Lxy/L/√(B.μx*B.μy) = B.Lxy/√(B.μx*B.μy)/L
    ring
  have H := h (lax B t ht0) ε he hu
  change zval (lax B t ht0)*s ≤ K^2*max D (zval (lax B t ht0)^2) ∨
    ∃ T d : ℕ, √(zval (lax B t ht0)*s)*log (1/ε) ≤ K*((T:ℝ)+1) ∧
      Nonempty (Distribution d T (lax B t ht0) ε) at H
  rw [hqv] at H
  have hkl : K^2 < L := by unfold L;nlinarith
  have hD1 : D < c*s := (le_mul_of_one_le_left hd'.le (one_le_pow₀ hL)).trans_lt (lt_of_not_ge ht)
  rcases H with hbad|⟨T,d,hr,⟨hD⟩⟩
  · rcases le_total (q^2) D with hqD|hDq
    · rw [max_eq_left hqD] at hbad
      apply False.elim;apply ht
      rw [← hq',mul_assoc L q,sq L,mul_assoc L L]
      exact mul_le_mul_of_nonneg_left (hbad.trans (mul_le_mul_of_nonneg_right hkl.le hd'.le)) hL'.le
    · rw [max_eq_right hDq] at hbad
      change c ≤ s at hc
      have hh : K^2*q < s :=
        (mul_lt_mul_of_pos_right hkl hq).trans_le (hq'.le.trans hc)
      linarith only [mul_lt_mul_of_pos_right hh hq,hbad]
  refine ⟨T,d,?_,⟨expand htb hD⟩⟩
  have hmain : Full.complexity B ≤ 2*L*√(q*s) := by
    have hs0 : 0 ≤ s := sqrt_nonneg _
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (by positivity : 0 ≤ q*s)]
    refine ⟨by positivity,?_⟩
    change xval B+yval B+c*s+c^2 ≤ _
    have hcc : c^2 ≤ c*s := by rw [sq];exact mul_le_mul_of_nonneg_left hc hc0.le
    have hq2 : c*s ≤ L^2*(q*s) := by
      conv_lhs => rw [← hq',mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith only [hcc,hq2,hD1,show xval B ≤ D from le_max_left _ _,show yval B ≤ D from le_max_right _ _]
  have hfac : 1 ≤ multiplier B ε ∧ multiplier B ε ≤ 2*log (1/ε) := factor_bounds _ _ _ he hu
  have h0 : 0 ≤ Full.complexity B := sqrt_nonneg _
  apply (mul_le_mul hmain hfac.2 (zero_le_one.trans hfac.1) (h0.trans hmain)).trans
  linarith only [mul_le_mul_of_nonneg_left hr hL'.le,
    mul_pos hL' (by positivity : 0 < (T:ℝ)+1)]

theorem width (B : Shape) :
    zval B ≤ √(xval B*yval B) ↔ B.Lxy ≤ √(B.Lx*B.Ly) := by
  have hp := sqrt_pos.mpr (mul_pos B.hx B.hy)
  unfold zval xval yval
  rw [div_mul_div_comm,sqrt_div (mul_nonneg (B.hx.le.trans B.hLx) (B.hy.le.trans B.hLy)),
    div_le_div_iff_of_pos_right hp]
end Sample
end Saddle.Hard
