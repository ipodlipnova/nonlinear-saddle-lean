import Saddle.TraceStop
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {A : Params}
local instance PriceMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance PriceBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi
theorem info_meas (w : Instance (V d) (V d) A) (i : Oracle.Id) : Measurable (info w i) := by
  fin_cases i
  · exact f_observable w
  · exact g_observable w
  · exact G_observable w

theorem data_meas (P : Method Ω d) (w : Instance (V d) (V d) A) (j : Oracle.Id) (r : Pt d) :
    Measurable (callsAt P (info w) j) ∧
    Measurable (fun ω ↦ distance A (answerAt P (info w) ω) r) := by
  obtain ⟨hn,hz⟩ := observable P (info w) (info_meas w) j
  exact ⟨hn,(error_observable A r).comp hz⟩

/-- Only the method, its seed law and the instance are needed to define cost and error. -/
def Price (A : Params) (j : Oracle.Id) (ε price : ℝ)
    (hard : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Method Ω d),
    (∀ w r, hard w → SaddleAt w.objective r →
      (∀ᵐ ω ∂σ, ∃ t, stopsAt P (info w) (start ω) t) ∧
      Stopping.MeetsOne σ (ε*distance A 0 r) (fun ω ↦ distance A (answerAt P (info w) ω) r)) →
    ∃ w, hard w ∧ ENNReal.ofReal price < ∫⁻ ω, (callsAt P (info w) j ω : ℝ≥0∞) ∂σ

theorem actual_price {j : Oracle.Id} {ε price : ℝ}
    {hard : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop}
    (h : Lower A j ε price hard) : Price A j ε price hard := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  apply h Ω σ P (fun w ↦ callsAt P (info w) j) (fun w ↦ answerAt P (info w))
  intro w r hw hr
  obtain ⟨ht,he⟩ := hp w r hw hr
  exact ⟨ht.mono (actual P (info w) j),he⟩

theorem price_f (A : Params) :
    Price A 0 (1/2) (√(A.Lf/A.μx)/16384)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.g = quad A.μy ∧ InfDiff w.f) :=
  actual_price (separated_f A)

theorem price_g (A : Params) :
    Price A 1 (1/2) (√(A.Lg/A.μy)/16384)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.f = quad A.μx ∧ InfDiff w.g) :=
  actual_price (separated_g A)

theorem price_G : ∃ K : ℝ, 0 < K ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (1+A.Lxx/A.μx) (1+A.Lyy/A.μy)) (A.Lxy / √(A.μx*A.μy))) →
    let Q := (Budgets.restarts ε : ℝ) * Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy
    Price A 2 ε (Q/K) (fun w ↦ w.f = quad A.μx ∧ w.g = quad A.μy ∧ SmoothPayoff w.G) := by
  obtain ⟨K,hK,h⟩ := paper_coupling
  exact ⟨K,hK,fun A ε he hu hc ↦ actual_price (h A ε he hu hc)⟩

end Multi
end Saddle.Hard.Sample
