import Saddle.AllBounds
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

def SmoothSuccess (B : Shape) (ε : ℝ) (σ : Measure Ω) (P : Ω → Rules d)
    (N : Full (V d) (V d) B → Ω → ℕ) :=
  ∀ (w : Full (V d) (V d) B) (r : Pt d), SmoothPayoff w.F → SaddleAt w.F r →
    Succeeds P σ (fullInfo w) (N w)
      (fun z ↦ distance B.params z r) (ε*distance B.params 0 r)

def SmoothSuccessG (A : Params) (ε : ℝ) (σ : Measure Ω) (P : Ω → Rules d)
    (N : Instance (V d) (V d) A → Ω → ℕ) :=
  ∀ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx → w.g = quad A.μy →
    SmoothPayoff w.G → SaddleAt w.objective r → Succeeds P σ (GInfo w) (N w)
      (fun z ↦ distance A z r) (ε*distance A 0 r)

theorem smooth_loosen {w : Full (V d) (V d) (combined A)} (h : SmoothPayoff w.F) :
    SmoothPayoff (loosen w).G := by
  unfold SmoothPayoff at h ⊢
  exact (h.sub (contDiff_const.mul (contDiff_fst.norm_sq (𝕜:=ℝ)))).add (contDiff_const.mul (contDiff_snd.norm_sq (𝕜:=ℝ)))

def SmoothPrice (B : Shape) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Rules d) (N : Full (V d) (V d) B → Ω → ℕ), JointRules P → SmoothSuccess B ε σ P N →
      ∃ w, SmoothPayoff w.F ∧ ENNReal.ofReal price < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ

def SmoothPriceG (A : Params) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Rules d) (N : Instance (V d) (V d) A → Ω → ℕ), JointRules P → SmoothSuccessG A ε σ P N →
      ∃ w, w.f = quad A.μx ∧ w.g = quad A.μy ∧ SmoothPayoff w.G ∧
        ENNReal.ofReal price < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ

theorem SmoothPrice.reduce {p q : ℝ} (h : SmoothPrice B ε p) (hu : q ≤ p) :
    SmoothPrice B ε q := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hm hp
  obtain ⟨w,hsm,hw⟩ := h Ω σ P N hm hp
  exact ⟨w,hsm,(ENNReal.ofReal_le_ofReal hu).trans_lt hw⟩

theorem SmoothPrice.transfer {p : ℝ} (h : SmoothPrice (combined A) ε p) :
    SmoothPriceG A ε p := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hm hp
  let Q := fun ω ↦ (P ω).change (stripInfo A)
  have he : SmoothSuccess (combined A) ε σ Q (fun w ↦ N (loosen w)) := by
    intro w r hsm hs
    apply Succeeds.recode
    exact hp (loosen w) r rfl rfl (smooth_loosen hsm)
      (show SaddleAt w.separate.objective r by rwa [Full.same_objective])
  obtain ⟨w,hsm,hw⟩ := h Ω σ Q _ (hm.strip A) he
  exact ⟨loosen w,rfl,rfl,smooth_loosen hsm,hw⟩

theorem smooth_G_reduction {A : Params} {K : ℝ} (hK : 0 < K) (he : 0 < ε) (hu : ε ≤ 1/2)
    (h : SmoothPrice (combined A) ε (Full.complexity (combined A)*multiplier (combined A) ε/K)) :
    SmoothPriceG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/(4*K)) := by
  let B := combined A
  have hc : couplingCost B ≤ 4*Full.complexity B := by
    have hh := (Comparison.equivalent (sub_nonneg.mpr ((one_le_div B.hx).mpr B.hLx))
      (sub_nonneg.mpr ((one_le_div B.hy).mpr B.hLy)) (div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy)))).2
    rwa [add_sub_cancel,add_sub_cancel] at hh
  have hf : 0 ≤ multiplier B ε := zero_le_one.trans (factor_bounds _ _ _ he hu).1
  apply SmoothPrice.transfer
  apply h.reduce
  rw [← (Axis.transfer A ε).1,← (Axis.transfer A ε).2,div_le_div_iff₀ (by positivity) hK]
  change couplingCost B * multiplier B ε*K ≤ Full.complexity B*multiplier B ε*(4*K)
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hf hK.le)]

theorem smooth_edge (B : Shape) (hz : 2 ≤ zval B)
    (he : 0 < ε) (hu : ε ≤ 1/2) : SmoothPrice B ε (zval B*log (1/ε)/256) := by
  obtain ⟨d,X,m,μ,hμ,⟨D⟩⟩ := Rotation.fixed_info B hz ε he hu
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hm hp
  obtain ⟨x,hx⟩ := D.expected he hm (fun x ↦ N (widen B (D.task x)))
    (fun x ↦ hp (widen B (D.task x)) (D.center x) (D.smooth x) (D.saddle x))
  refine ⟨widen B (D.task x),D.smooth x,(ENNReal.ofReal_le_ofReal ?_).trans_lt hx⟩
  linarith only [Quadratic.bilinear_budget (show 0 < zval B by linarith) he hu]

theorem smooth_full : ∃ L : ℝ, 0 < L ∧
    ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
      SmoothPrice B ε (Full.complexity B * multiplier B ε / L) := by
  obtain ⟨K,hK,h⟩ := finite_base
  let C := (256:ℝ)
  have hC : 0 < C := by unfold C;norm_num
  let L := K+4*C
  have hL : 0 < L := by unfold L;positivity
  refine ⟨L,hL,?_⟩
  intro B ε he hu
  have hf : 1 ≤ multiplier B ε := (factor_bounds _ _ _ he hu).1
  have hn := mul_nonneg (show 0 ≤ Full.complexity B from sqrt_nonneg _) (zero_le_one.trans hf)
  by_cases hc : covered B
  · obtain ⟨T,d,hb,⟨D⟩⟩ := h B ε he hu hc
    refine ⟨d,?_⟩
    intro Ω _ σ _ P N _ hp
    obtain ⟨u,hc'⟩ := D.almost (σ:=σ) he P (fun u ↦ N (D.w u))
      (fun u ↦ hp (D.w u) (D.r u) (D.smooth u) (D.saddle u).unique.1)
    exact ⟨D.w u,D.smooth u,(ENNReal.ofReal_le_ofReal
      ((div_le_div_of_nonneg_left hn hK (show K ≤ L by unfold L;linarith)).trans hb)).trans_lt hc'⟩
  obtain ⟨hz,hb,hs⟩ := strong_only B hc
  apply (smooth_edge B hz he hu).reduce
  have he' : multiplier B ε = 2*log (1/ε) := if_pos hs
  rw [he',div_le_div_iff₀ hL hC]
  have hpos : 0 ≤ log (1/ε) := by linarith [log_half he hu]
  unfold L
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ log (1/ε)*C by positivity),
    show 0 ≤ zval B*log (1/ε)*K from mul_nonneg (mul_nonneg (by linarith) hpos) hK.le]


theorem smooth_G : ∃ L : ℝ, 0 < L ∧
    ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    SmoothPriceG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/L) := by
  obtain ⟨K,hK,h⟩ := smooth_full
  exact ⟨4*K,by positivity,fun A ε he hu ↦ smooth_G_reduction hK he hu (h _ _ he hu)⟩

end Sample
end Saddle.Hard
