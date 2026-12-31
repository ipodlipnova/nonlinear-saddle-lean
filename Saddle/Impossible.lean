import Saddle.MixedRandom

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


open Saddle.Hard.Axis
open scoped ENNReal

/-- The diagonal/mixed gap survives randomization. The scale, dimension,
and distribution all precede the algorithm. -/
theorem random_gap (C : ℝ) (hc : 0 < C) :
    ∃ (t : ℝ) (T d : ℕ), 1 ≤ t ∧ C*(1+t^2+t^2) < ((T:ℝ)+1)/32 ∧
      Nonempty (Distribution d T (combined (testFamily t)) (1/2)) := by
  obtain ⟨K,hK,h⟩ := mixed_random
  let t := 1+K+192*K*C
  have hp := zero_lt_one.trans_le hK
  have ht : K < t := by unfold t;linarith [mul_pos hp hc]
  have h1 := hK.trans ht.le
  have ht' := hp.trans ht
  have he : (0:ℝ) < 1/2 := by norm_num
  have hu := h (combined (testFamily t)) (1/2) he le_rfl
  simp only [combined,testFamily,div_one,mul_one,sqrt_one,max_self,
    max_eq_left (show (t^2)^2 ≤ 1+t^4 by nlinarith),sqrt_mul_self (show 0 ≤ 1+t^4 by positivity)] at hu
  rcases hu with hs|⟨T,d,hb,hd⟩
  · have hh := mul_lt_mul_of_pos_right (show K^2 < t^2 by nlinarith) (show 0 < 1+t^4 by positivity)
    linarith only [hh,hs]
  refine ⟨t,T,d,h1,?_,hd⟩
  have ht3 : t^3 ≤ √(t^2*(1+t^4)) := by
    exact (le_sqrt (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg t])
  have hs : t^3 ≤ 2*(K*((T:ℝ)+1)) := by
    have hl := log_half he le_rfl
    linarith only [hb,mul_le_mul ht3 hl zero_le_one (sqrt_nonneg _)]
  have hw : 192*K*C < t := by unfold t;linarith
  apply lt_of_mul_lt_mul_left _ hp.le
  have hn : 1+t^2+t^2 ≤ 3*t^2 := by nlinarith
  linarith only [hs,mul_le_mul_of_nonneg_left hn (mul_pos hp hc).le,
    mul_lt_mul_of_pos_right hw (by positivity : 0 < t^2)]

theorem no_root_random (C : ℝ) (hc : 0 < C) :
    ∃ (t : ℝ) (d : ℕ), 1 ≤ t ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Tree (V d)), Reliable (testFamily t) (1/2) σ P →
      ∃ w : Instance (V d) (V d) (testFamily t), w.f = quad 1 ∧ w.g = quad 1 ∧
        ENNReal.ofReal (C*(1+t^2+t^2)) <
          ∫⁻ ω, (validCost (testFamily t) w (P ω) : ℝ≥0∞) ∂σ := by
  obtain ⟨t,T,d,ht,hb,⟨D⟩⟩ := random_gap C hc
  refine ⟨t,d,ht,?_⟩
  intro Ω _ σ _ P hp
  obtain ⟨w,hf,hg,hc'⟩ := D.charge (by norm_num) P hp
  exact ⟨w,hf,hg,(ENNReal.ofReal_le_ofReal hb.le).trans_lt hc'⟩
end Sample
end Saddle.Hard
