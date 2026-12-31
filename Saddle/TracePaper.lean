import Saddle.TraceObservations
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]

open Saddle.Budgets

def expected (P : Ω → Rules d) (σ : Measure Ω) (o : Access d) :=
  ∫⁻ ω, ((P ω).index o : ℝ≥0∞) ∂σ

theorem cap_implies_expected {P : Ω → Rules d} {o : Access d} {K : ℝ}
    (h : ∀ᵐ ω ∂σ, ((P ω).index o : ℝ) ≤ K) :
    expected P σ o ≤ ENNReal.ofReal K := by
  have he := lintegral_mono_ae (μ := σ) (f := fun ω ↦ ((P ω).index o : ℝ≥0∞))
    (g := fun _ ↦ ENNReal.ofReal K)
    (h.mono fun ω hω ↦ by simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hω)
  simpa only [expected,lintegral_const,measure_univ,mul_one] using he

def PaperCostFull (B : Shape) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Rules d), FiniteHistory P →
    (∀ (w : Full (V d) (V d) B) (r : Pt d), SmoothPayoff w.F → SaddleAt w.F r →
      Criterion P σ (fullInfo w) (fun z ↦ distance B.params z r) (ε*distance B.params 0 r)) →
    ∃ w : Full (V d) (V d) B, SmoothPayoff w.F ∧ ENNReal.ofReal price < expected P σ (fullInfo w)

def PaperCostG (A : Params) (ε price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Rules d), FiniteHistory P →
    (∀ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx → w.g = quad A.μy →
      SmoothPayoff w.G → SaddleAt w.objective r →
      Criterion P σ (GInfo w) (fun z ↦ distance A z r) (ε*distance A 0 r)) →
    ∃ w : Instance (V d) (V d) A, w.f = quad A.μx ∧ w.g = quad A.μy ∧
      SmoothPayoff w.G ∧ ENNReal.ofReal price < expected P σ (GInfo w)

theorem cost_full {ε price : ℝ} (h : SmoothPrice B ε price) : PaperCostFull B ε price := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp hs
  have hm := (joint_iff_finite P).mpr hp
  exact h Ω σ P (fun w ω ↦ (P ω).index (fullInfo w)) hm fun w r hsm hr ↦
    (criterion_iff hm (full_observable w) (error_observable _ r)).mp (hs w r hsm hr)

theorem cost_G {ε price : ℝ} (h : SmoothPriceG A ε price) : PaperCostG A ε price := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp hs
  have hm := (joint_iff_finite P).mpr hp
  exact h Ω σ P (fun w ω ↦ (P ω).index (GInfo w)) hm fun w r hf hg hsm hr ↦
    (criterion_iff hm (G_observable w) (error_observable _ r)).mp (hs w r hf hg hsm hr)

theorem paper_full : ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (B.Lx/B.μx) (B.Ly/B.μy)) (B.Lxy / √(B.μx*B.μy))) →
    let Q := (restarts ε : ℝ) * Full.complexity B
    PaperCostFull B ε (Q/K) ∧
    ∀ (d : ℕ) (u : Pt d), ∃ (q : Rules d) (N : Full (V d) (V d) B → ℕ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ],
      JointRules (fun _ : Ω ↦ q) ∧ FiniteHistory (fun _ : Ω ↦ q) ∧
      ∀ (w : Full (V d) (V d) B) (r : Pt d), SaddleAt w.F r →
        Attains σ q (fullInfo w) (N w) (fun z ↦ distance B.params z r)
          (ε * distance B.params u r) (12 * Budgets.factor 4 * Q) := by
  obtain ⟨K,hK,h⟩ := sharp_measurable_full
  exact ⟨K,hK,fun B ε he hu hc ↦
    ⟨cost_full (h _ ε he hu hc).1,(h _ ε he hu hc).2⟩⟩

theorem paper_G : ∃ K : ℝ, 0 < K ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (1+A.Lxx/A.μx) (1+A.Lyy/A.μy)) (A.Lxy / √(A.μx*A.μy))) →
    let Q := (restarts ε : ℝ) * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy
    PaperCostG A ε (Q/K) ∧
    ∀ (d : ℕ) (u : Pt d), ∃ (q : Rules d) (N : Instance (V d) (V d) A → ℕ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ],
      JointRules (fun _ : Ω ↦ q) ∧ FiniteHistory (fun _ : Ω ↦ q) ∧
      ∀ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx → w.g = quad A.μy →
        SaddleAt w.objective r → Attains σ q (GInfo w) (N w) (fun z ↦ distance A z r)
          (ε * distance A u r) (3 * Budgets.factor 4 * Q) := by
  obtain ⟨K,hK,h⟩ := sharp_measurable_G
  exact ⟨K,hK,fun A ε he hu hc ↦
    ⟨cost_G (h _ ε he hu hc).1,(h _ ε he hu hc).2⟩⟩


def PaperCostAxis (A : Params) (α : ℝ)
    (access : ∀ {d : ℕ}, Instance (V d) (V d) A → Access d)
    (free : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d), FiniteHistory P →
      (∀ w r, (∀ x y, w.G x y = 0) → free w → SaddleAt w.objective r →
        Criterion P σ (access w) (fun z ↦ distance A z r) (1/2*distance A 0 r)) →
      ∃ w, (∀ x y, w.G x y = 0) ∧ free w ∧
        ENNReal.ofReal (√α/16384) < expected P σ (access w)

local instance TraceAxisMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance TraceAxisBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

theorem cost_axis {α : ℝ}
    {access : ∀ {d : ℕ}, Instance (V d) (V d) A → Access d}
    {free : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop}
    (ho : ∀ {d : ℕ} (w : Instance (V d) (V d) A), Measurable (access w))
    (h : AxisHistory A α (1/2) access free) : PaperCostAxis A α access free := by
  obtain ⟨T,d,hT,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp hs
  have hm := (joint_iff_finite P).mpr hp
  obtain ⟨w,h0,hf,hw⟩ := h Ω σ P (fun w ω ↦ (P ω).index (access w))
    fun w r h0 hf hr ↦ (criterion_iff hm (ho w) (error_observable _ r)).mp (hs w r h0 hf hr)
  refine ⟨w,h0,hf,lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hw⟩
  have hh : √α ≤ 512*((T:ℝ)+1) := by
    refine le_trans (le_mul_of_one_le_right (sqrt_nonneg α) ?_) hT
    split
    · have hlog := log_half (ε := 1/2) (by norm_num) le_rfl
      linarith
    · exact le_rfl
  linarith

theorem paper_f (A : Params) :
    PaperCostAxis A (A.Lf/A.μx) fInfo (fun w ↦ w.g = quad A.μy ∧ InfDiff w.f) :=
  cost_axis f_observable (smooth_f A (by norm_num) le_rfl)

theorem paper_g (A : Params) :
    PaperCostAxis A (A.Lg/A.μy) gInfo (fun w ↦ w.f = quad A.μx ∧ InfDiff w.g) :=
  cost_axis g_observable (smooth_g A (by norm_num) le_rfl)

theorem paper_common : ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (L : ℝ), B.Lxy = L →
    PaperCostFull B (1/2) (L / √(B.μx * B.μy) / K) := by
  obtain ⟨K,hK,h⟩ := common_lower
  exact ⟨K,hK,fun B L hB ↦ cost_full (h B L hB)⟩

end Saddle.Hard.Sample

