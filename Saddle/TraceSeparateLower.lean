import Saddle.TraceFree
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]

namespace Multi

def Lower (A : Params) (j : Oracle.Id) (ε price : ℝ)
    (hard : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Method Ω d) (N : Instance (V d) (V d) A → Ω → ℕ)
    (Z : Instance (V d) (V d) A → Ω → Pt d),
    (∀ w r, hard w → SaddleAt w.objective r →
      Accuracy P σ j (info w) (N w) (Z w) (fun z ↦ distance A z r) (ε*distance A 0 r)) →
    ∃ w, hard w ∧ ENNReal.ofReal price < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ

theorem reduction {j : Oracle.Id} {ε price : ℝ}
    {hard : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop}
    (hfree : ∀ {d : ℕ} (w : Instance (V d) (V d) A), hard w →
      ∀ i, i ≠ j → info w i = known A i)
    (h : ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
       (P : Ω → Rules d), FiniteHistory P →
       (∀ w r, hard w → SaddleAt w.objective r →
         Criterion P σ (info w j) (fun z ↦ distance A z r) (ε*distance A 0 r)) →
       ∃ w, hard w ∧ ENNReal.ofReal price < expected P σ (info w j)) :
    Lower A j ε price hard := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N Z hp
  obtain ⟨w,hw,hc⟩ := h Ω σ (single P j (known A))
    ((joint_iff_finite _).mp (single_joint P j _ (known_meas A)))
    (fun w r hw hr ↦ accuracy (hfree _ hw) (hp w r hw hr))
  obtain ⟨r,hr,_⟩ := w.saddle_exists
  exact ⟨w,hw,hc.trans_eq (cost (hfree _ hw) (hp w r hw hr).1)⟩

theorem separated_G {ε price : ℝ} (h : PaperCostG A ε price) :
    Lower A 2 ε price (fun w ↦ w.f = quad A.μx ∧ w.g = quad A.μy ∧ SmoothPayoff w.G) := by
  apply reduction
  · intro d w hw i hi
    fin_cases i
    · exact fixed_f hw.1
    · exact fixed_g hw.2.1
    · exact (hi rfl).elim
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hm hp
  obtain ⟨w,hf,hg,hs,hc⟩ := h Ω σ P hm (fun w r hf hg hs ↦ hp w r ⟨hf,hg,hs⟩)
  exact ⟨w,⟨hf,hg,hs⟩,hc⟩

theorem separated_f (A : Params) :
    Lower A 0 (1/2) (√(A.Lf/A.μx)/16384)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.g = quad A.μy ∧ InfDiff w.f) := by
  apply reduction
  · intro d w hw i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact fixed_g hw.2.1
    · exact fixed_G hw.1
  obtain ⟨d,h⟩ := paper_f A
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hm hp
  obtain ⟨w,h0,hf,hc⟩ := h Ω σ P hm (fun w r h0 hf ↦ hp w r ⟨h0,hf⟩)
  exact ⟨w,⟨h0,hf⟩,hc⟩

theorem separated_g (A : Params) :
    Lower A 1 (1/2) (√(A.Lg/A.μy)/16384)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.f = quad A.μx ∧ InfDiff w.g) := by
  apply reduction
  · intro d w hw i hi
    fin_cases i
    · exact fixed_f hw.2.1
    · exact (hi rfl).elim
    · exact fixed_G hw.1
  obtain ⟨d,h⟩ := paper_g A
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hm hp
  obtain ⟨w,h0,hf,hc⟩ := h Ω σ P hm (fun w r h0 hf ↦ hp w r ⟨h0,hf⟩)
  exact ⟨w,⟨h0,hf⟩,hc⟩

theorem paper_coupling : ∃ K : ℝ, 0 < K ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (1+A.Lxx/A.μx) (1+A.Lyy/A.μy)) (A.Lxy / √(A.μx*A.μy))) →
    let Q := (Budgets.restarts ε : ℝ) * Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy
    Lower A 2 ε (Q/K) (fun w ↦ w.f = quad A.μx ∧ w.g = quad A.μy ∧ SmoothPayoff w.G) := by
  obtain ⟨K,hK,h⟩ := paper_G
  exact ⟨K,hK,fun A ε he hu hc ↦ separated_G (h A ε he hu hc).1⟩

end Multi

end Saddle.Hard.Sample

