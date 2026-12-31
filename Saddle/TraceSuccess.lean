import Saddle.TraceRun
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]

def AllThree (σ : Measure Ω) (r : ℝ) (e : Ω → ℝ) :=
  2 / 3 ≤ σ.real {ω | e ω ≤ r} ∧
  (∫⁻ ω, ENNReal.ofReal (e ω) ∂σ) ≤ ENNReal.ofReal r ∧
  (∫⁻ ω, ENNReal.ofReal (e ω ^ 2) ∂σ) ≤ ENNReal.ofReal (r ^ 2)

theorem allThree_const (σ : Measure Ω) [IsProbabilityMeasure σ] {x r : ℝ}
    (hx : 0 ≤ x) (h : x ≤ r) : AllThree σ r (fun _ ↦ x) := by
  refine ⟨?_,?_,?_⟩
  · rw [show { _ω : Ω | x ≤ r } = Set.univ by ext; simp [h],probReal_univ]
    norm_num
  · rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_le_ofReal h
  · rw [lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx h 2)

def Attains (σ : Measure Ω) (p : Rules d) (o : Access d) (n : ℕ)
    (ρ : Pt d → ℝ) (r price : ℝ) :=
  let P := fun _ : Ω ↦ p
  let N := fun _ : Ω ↦ n
  let e := fun ω ↦ ρ ((P ω).out ((P ω).logbook o (N ω)))
  Succeeds P σ o N ρ r ∧ (∀ ω, (P ω).first o (N ω)) ∧ (∀ ω, e ω ≤ r) ∧
    AllThree σ r e ∧ (∀ ω, (N ω : ℝ) ≤ price) ∧
    (∫⁻ ω, (N ω : ℝ≥0∞) ∂σ) ≤ ENNReal.ofReal price

namespace Tape
theorem attains (σ : Measure Ω) [IsProbabilityMeasure σ] (p : Tree (V d))
    (o : Access d) (ρ : Pt d → ℝ) {r price : ℝ} (hn : ∀ z, 0 ≤ ρ z)
    (he : ρ (p.run (fun _ z ↦ (o z).2)) ≤ r) (hc : (calls p o : ℝ) ≤ price) :
    Attains σ (policy p) o (calls p o) ρ r price := by
  have ha : ρ ((policy p).out ((policy p).logbook o (calls p o))) ≤ r := by
    rw [output]; exact he
  have h := allThree_const σ (hn _) ha
  refine ⟨⟨measurable_const,measurable_const,Filter.Eventually.of_forall (fun _ ↦ first p o),
      Or.inl h.1⟩,fun _ ↦ first p o,fun _ ↦ ha,h,fun _ ↦ hc,?_⟩
  rw [lintegral_const,measure_univ,mul_one]
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hc

end Tape

end Saddle.Hard.Sample

