import Saddle.HistoryBound

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Saddle.Hard.Axis
open scoped ENNReal
variable {B : Shape} {A : Params}
variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]

/-- Both known objectives are available in closed form at no cost.
Only calls returning the value of G and its two gradients enter N. -/
def HonestG (A : Params) (ε : ℝ) (σ : Measure Ω) (P : Ω → Rules d)
    (N : Instance (V d) (V d) A → Ω → ℕ) :=
  ∀ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx → w.g = quad A.μy →
    SaddleAt w.objective r → Succeeds P σ (GInfo w) (N w)
      (fun z ↦ distance A z r) (ε*distance A 0 r)

def HistoryPriceG (A : Params) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Rules d) (N : Instance (V d) (V d) A → Ω → ℕ), HonestG A ε σ P N →
      ∃ w, w.f = quad A.μx ∧ w.g = quad A.μy ∧
        ENNReal.ofReal price < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ

theorem HistoryPrice.reduce {p q : ℝ} (h : HistoryPrice B ε p) (hu : q ≤ p) :
    HistoryPrice B ε q := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hp
  obtain ⟨w,hw⟩ := h Ω σ P N hp
  exact ⟨w,(ENNReal.ofReal_le_ofReal hu).trans_lt hw⟩

theorem HistoryPrice.transfer {p : ℝ} (h : HistoryPrice (combined A) ε p) :
    HistoryPriceG A ε p := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hp
  let Q := fun ω ↦ (P ω).change (stripInfo A)
  have he : Honest (combined A) ε σ Q (fun w ↦ N (loosen w)) := by
    intro w r hs
    apply Succeeds.recode
    exact hp (loosen w) r rfl rfl
      (show SaddleAt w.separate.objective r by rwa [Full.same_objective])
  obtain ⟨w,hw⟩ := h Ω σ Q _ he
  exact ⟨loosen w,rfl,rfl,hw⟩

theorem history_G_reduction {A : Params} {K : ℝ} (hK : 0 < K) (he : 0 < ε) (hu : ε ≤ 1/2)
    (h : HistoryPrice (combined A) ε (Full.complexity (combined A)*multiplier (combined A) ε/K)) :
    HistoryPriceG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/(4*K)) := by
  let B := combined A
  have hc : couplingCost B ≤ 4*Full.complexity B := by
    have hh := (Comparison.equivalent (sub_nonneg.mpr ((one_le_div B.hx).mpr B.hLx))
      (sub_nonneg.mpr ((one_le_div B.hy).mpr B.hLy)) (div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy)))).2
    rwa [add_sub_cancel,add_sub_cancel] at hh
  have hf : 0 ≤ multiplier B ε := zero_le_one.trans (factor_bounds _ _ _ he hu).1
  apply HistoryPrice.transfer
  apply h.reduce
  rw [← (Axis.transfer A ε).1,← (Axis.transfer A ε).2,div_le_div_iff₀ (by positivity) hK]
  change couplingCost B * multiplier B ε*K ≤ Full.complexity B*multiplier B ε*(4*K)
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hf hK.le)]

theorem history_G : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (reach A ∨ (0 < A.Lxx ∧ 0 < A.Lyy)) →
    HistoryPriceG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/L) := by
  obtain ⟨K,hK,h⟩ := history_full
  refine ⟨4*K,by positivity,?_⟩
  intro A ε he hu hc
  apply history_G_reduction hK he hu
  apply h _ _ he hu
  exact hc.imp (reach_iff A).mp (fun h ↦ ⟨lt_add_of_pos_right _ h.1,lt_add_of_pos_right _ h.2⟩)

theorem no_root_history (C : ℝ) (hc : 0 < C) :
    ∃ t : ℝ, 1 ≤ t ∧ HistoryPriceG (testFamily t) (1/2) (C*(1+t^2+t^2)) := by
  obtain ⟨t,T,d,ht,hb,hD⟩ := random_gap C hc
  refine ⟨t,ht,HistoryPrice.transfer (FinitePrice.history ?_ (by norm_num))⟩
  exact ⟨T,d,hb.le,hD⟩
end Sample
end Saddle.Hard
