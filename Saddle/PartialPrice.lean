import Saddle.PartialStop
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi.Partial

open scoped ENNReal

/-- Two simulations for arbitrary jointly measurable randomized decision rules.
Quantifiers over the access map and random seed come after the new policy. -/
theorem simulations (Ω : Type) [MeasurableSpace Ω] (d : ℕ) :
    (∀ P : Method Ω d, ∃ Q : Ω → Rules d, FiniteHistory Q ∧
      ∀ (O : Access d) (u : Ω),
        (∀ t, (Q u).stops O t ↔ stopsAt P (channel O) (start u) t) ∧
        (Q u).index O = time P (channel O) (start u) ∧
        (Q u).out ((Q u).logbook O ((Q u).index O)) = answerAt P (channel O) u) ∧
    (∀ Q : Ω → Rules d, FiniteHistory Q → ∃ P : Method Ω d,
      ∀ (O : Access d) (u : Ω),
        (∀ t, stopsAt P (channel O) (start u) t ↔ ∃ k, t = 2*k ∧ (Q u).stops O k) ∧
        time P (channel O) (start u) = 2 * (Q u).index O ∧
        answerAt P (channel O) u = (Q u).out ((Q u).logbook O ((Q u).index O))) :=
  ⟨fun P ↦ ⟨joint P,joint_finite P,fun O u ↦ ⟨stop_joint P u O,one_for_one P u O⟩⟩,
    fun Q hQ ↦ ⟨split Q hQ,fun O u ↦ ⟨stop_split Q hQ O u,two_for_one Q hQ O u⟩⟩⟩

/-- Lower bound with separate charging of the partial gradients and known
quadratic objectives. The paid quantity is the total, never an individual count. -/
theorem partial_price {A : Params} {ε L : ℝ} (h : PaperCostG A ε L) :
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Method Ω d),
      (∀ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx → w.g = quad A.μy →
        SmoothPayoff w.G → SaddleAt w.objective r →
        (∀ᵐ u ∂σ, ∃ t, stopsAt P (channel (GInfo w)) (start u) t) ∧
        Stopping.MeetsOne σ (ε*distance A 0 r) (fun u ↦
          distance A (answerAt P (channel (GInfo w)) u) r)) →
      ∃ w : Instance (V d) (V d) A, w.f = quad A.μx ∧ w.g = quad A.μy ∧
        SmoothPayoff w.G ∧ ENNReal.ofReal L <
          ∫⁻ u, (time P (channel (GInfo w)) (start u) : ℝ≥0∞) ∂σ := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  obtain ⟨Q,hQ,hq⟩ := (simulations Ω d).1 P
  have hh (O : Access d) (u : Ω) := (hq O u).2.2
  have ht (O : Access d) (u : Ω) (t : ℕ) := (hq O u).1 t
  have hi (O : Access d) (u : Ω) := (hq O u).2.1
  have hs := h Ω σ Q hQ
  unfold Criterion expected at hs
  simp only [hh,ht] at hs
  simp only [hi] at hs
  exact hs hp

end Multi.Partial
open scoped ENNReal
open Saddle.Budgets
theorem paper_partial : ∃ K : ℝ, 0 < K ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (1+A.Lxx/A.μx) (1+A.Lyy/A.μy)) (A.Lxy / √(A.μx*A.μy))) →
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Multi.Method Ω d),
      (∀ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx → w.g = quad A.μy →
        SmoothPayoff w.G → SaddleAt w.objective r →
        (∀ᵐ u ∂σ, ∃ t, Multi.stopsAt P (Multi.Partial.channel (GInfo w)) (Multi.start u) t) ∧
        Stopping.MeetsOne σ (ε*distance A 0 r) (fun u ↦
          distance A (Multi.answerAt P (Multi.Partial.channel (GInfo w)) u) r)) →
      ∃ w : Instance (V d) (V d) A, w.f = quad A.μx ∧ w.g = quad A.μy ∧
        SmoothPayoff w.G ∧ ENNReal.ofReal
          ((restarts ε : ℝ) * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy/K) <
          ∫⁻ u, (Multi.time P (Multi.Partial.channel (GInfo w)) (Multi.start u) : ℝ≥0∞) ∂σ := by
  obtain ⟨K,hK,h⟩ := paper_G
  exact ⟨K,hK,fun A ε he hu hc ↦ Multi.Partial.partial_price (h A ε he hu hc).1⟩

end Saddle.Hard.Sample
