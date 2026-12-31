import Saddle.HistoryLaw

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

def BorelPrice (B : Shape) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Rules d) (N : Full (V d) (V d) B → Ω → ℕ), JointRules P → Honest B ε σ P N →
      ∃ w, ENNReal.ofReal price < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ

def BorelPriceG (A : Params) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Rules d) (N : Instance (V d) (V d) A → Ω → ℕ), JointRules P → HonestG A ε σ P N →
      ∃ w, w.f = quad A.μx ∧ w.g = quad A.μy ∧
        ENNReal.ofReal price < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ

theorem BorelPrice.reduce {p q : ℝ} (h : BorelPrice B ε p) (hu : q ≤ p) :
    BorelPrice B ε q := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hm hp
  obtain ⟨w,hw⟩ := h Ω σ P N hm hp
  exact ⟨w,(ENNReal.ofReal_le_ofReal hu).trans_lt hw⟩

theorem BorelPrice.transfer {p : ℝ} (h : BorelPrice (combined A) ε p) :
    BorelPriceG A ε p := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hm hp
  let Q := fun ω ↦ (P ω).change (stripInfo A)
  have he : Honest (combined A) ε σ Q (fun w ↦ N (loosen w)) := by
    intro w r hs
    apply Succeeds.recode
    exact hp (loosen w) r rfl rfl
      (show SaddleAt w.separate.objective r by rwa [Full.same_objective])
  obtain ⟨w,hw⟩ := h Ω σ Q _ (hm.strip A) he
  exact ⟨loosen w,rfl,rfl,hw⟩

theorem borel_G_reduction {A : Params} {K : ℝ} (hK : 0 < K) (he : 0 < ε) (hu : ε ≤ 1/2)
    (h : BorelPrice (combined A) ε (Full.complexity (combined A)*multiplier (combined A) ε/K)) :
    BorelPriceG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/(4*K)) := by
  let B := combined A
  have hc : couplingCost B ≤ 4*Full.complexity B := by
    have hh := (Comparison.equivalent (sub_nonneg.mpr ((one_le_div B.hx).mpr B.hLx))
      (sub_nonneg.mpr ((one_le_div B.hy).mpr B.hLy)) (div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy)))).2
    rwa [add_sub_cancel,add_sub_cancel] at hh
  have hf : 0 ≤ multiplier B ε := zero_le_one.trans (factor_bounds _ _ _ he hu).1
  apply BorelPrice.transfer
  apply h.reduce
  rw [← (Axis.transfer A ε).1,← (Axis.transfer A ε).2,div_le_div_iff₀ (by positivity) hK]
  change couplingCost B * multiplier B ε*K ≤ Full.complexity B*multiplier B ε*(4*K)
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hf hK.le)]

/-- The probability statement for capped decisions, proved in ConcreteFrames. -/
def FixedInfo := ∀ B : Shape, 2 ≤ zval B → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
  ∃ (d : ℕ) (X : Type) (_ : MeasurableSpace X) (μ : Measure X),
    IsProbabilityMeasure μ ∧
    Nonempty (HistoryLaw d (Quadratic.budget (Quadratic.bilinear (zval B)) ε) (tight B) ε μ)

theorem edge_price (hyp : FixedInfo) (B : Shape) (hz : 2 ≤ zval B)
    (he : 0 < ε) (hu : ε ≤ 1/2) : BorelPrice B ε (zval B*log (1/ε)/256) := by
  obtain ⟨d,X,m,μ,hμ,⟨D⟩⟩ := hyp B hz ε he hu
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hm hp
  obtain ⟨x,hx⟩ := D.expected he hm (fun x ↦ N (widen B (D.task x)))
    (fun x ↦ hp (widen B (D.task x)) (D.center x) (D.saddle x))
  refine ⟨widen B (D.task x),(ENNReal.ofReal_le_ofReal ?_).trans_lt hx⟩
  linarith only [Quadratic.bilinear_budget (show 0 < zval B by linarith) he hu]

theorem all_history_of_edge (hyp : FixedInfo) : ∃ L : ℝ, 0 < L ∧
    ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
      BorelPrice B ε (Full.complexity B * multiplier B ε / L) := by
  obtain ⟨K,hK,h⟩ := history_full
  let C := (256:ℝ)
  have hC : 0 < C := by unfold C;norm_num
  let L := K+4*C
  have hL : 0 < L := by unfold L;positivity
  refine ⟨L,hL,?_⟩
  intro B ε he hu
  have hf : 1 ≤ multiplier B ε := (factor_bounds _ _ _ he hu).1
  have hn := mul_nonneg (show 0 ≤ Full.complexity B from sqrt_nonneg _) (zero_le_one.trans hf)
  by_cases hc : region B
  · obtain ⟨d,h'⟩ := h B ε he hu hc
    have hh : BorelPrice B ε (Full.complexity B * multiplier B ε / K) :=
      ⟨d,fun Ω _ σ _ P N _ hp ↦ h' Ω σ P N hp⟩
    exact hh.reduce (div_le_div_of_nonneg_left hn hK (by unfold L;linarith))
  obtain ⟨_,_,hz,hb,hs⟩ := boundary hc
  apply (edge_price hyp B hz he hu).reduce
  have he' : multiplier B ε = 2*log (1/ε) := if_pos hs
  rw [he',div_le_div_iff₀ hL hC]
  have hpos : 0 ≤ log (1/ε) := by linarith [log_half he hu]
  unfold L
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ log (1/ε)*C by positivity),
    show 0 ≤ zval B*log (1/ε)*K from mul_nonneg (mul_nonneg (by linarith) hpos) hK.le]


theorem all_G_of_edge (hyp : FixedInfo) : ∃ L : ℝ, 0 < L ∧
    ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    BorelPriceG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/L) := by
  obtain ⟨K,hK,h⟩ := all_history_of_edge hyp
  exact ⟨4*K,by positivity,fun A ε he hu ↦ borel_G_reduction hK he hu (h _ _ he hu)⟩

end Sample
end Saddle.Hard
