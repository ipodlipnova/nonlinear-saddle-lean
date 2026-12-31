import Saddle.TraceSuccess
import Saddle.TraceJoint
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]

open Saddle.Budgets Tape
theorem measurable_separate (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pt d) :
    ∃ program : Plan (Pt d) (Pt d), Regular (fun _ : Unit ↦ program) ∧
      (∀ (Ω : Type) [MeasurableSpace Ω], LabelHistory (fun _ : Ω ↦ program)) ∧
      ∀ w : Instance (V d) (V d) A,
      let o := Instance.oracle A w
      let z := program.run o
      (∀ r, SaddleAt w.objective r → distance A z r ≤ ε * distance A u r) ∧
      (program.count o 0 : ℝ) ≤ restarts ε * (Budgets.factor 4 * √(A.Lf/A.μx)) ∧
      (program.count o 1 : ℝ) ≤ restarts ε * (Budgets.factor 4 * √(A.Lg/A.μy)) ∧
      (program.count o 2 : ℝ) ≤ restarts ε *
        (3 * Budgets.factor 4 * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy) := by
  obtain ⟨p,hp,h⟩ := Separate.simultaneous A hε u
  exact ⟨p,hp,fun _ _ ↦ labels hp,h⟩

/-- A common policy before the instance, even before the choice of seed law.
The algorithm ignores any optional function values. -/
theorem measurable_full (B : Shape) {ε : ℝ} (hε : 0 < ε) (u : Pt d) :
    ∃ (q : Rules d) (N : Full (V d) (V d) B → ℕ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ],
      JointRules (fun _ : Ω ↦ q) ∧ FiniteHistory (fun _ : Ω ↦ q) ∧
      ∀ (w : Full (V d) (V d) B) (r : Pt d), SaddleAt w.F r →
        Attains σ q (fullInfo w) (N w) (fun z ↦ distance B.params z r)
          (ε * distance B.params u r) (12 * Budgets.factor 4 * ((restarts ε : ℝ) * Full.complexity B)) := by
  obtain ⟨p,hp,h⟩ := Joint.upper B hε u
  refine ⟨policy p,fun w ↦ calls p (fullInfo w),?_⟩
  intro Ω _ σ _
  refine ⟨joint hp,(joint_iff_finite _).mp (joint hp),?_⟩
  intro w r hr
  apply attains σ p (fullInfo w) (fun z ↦ distance B.params z r) (fun _ ↦ sqrt_nonneg _) ((h w).1 r hr)
  exact (h w).2.trans_eq (by ring)

/-- The policy actually uses just the paid oracle on this subclass. -/
theorem measurable_G (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pt d) :
    ∃ (q : Rules d) (N : Instance (V d) (V d) A → ℕ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ],
      JointRules (fun _ : Ω ↦ q) ∧ FiniteHistory (fun _ : Ω ↦ q) ∧
      ∀ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx → w.g = quad A.μy →
        SaddleAt w.objective r → Attains σ q (GInfo w) (N w) (fun z ↦ distance A z r)
          (ε * distance A u r) (3 * Budgets.factor 4 *
            ((restarts ε : ℝ) * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy)) := by
  obtain ⟨p,hp,h⟩ := Separate.simultaneous A hε u
  have ht := regular_paid A hp
  refine ⟨policy (Tape.paid A p),fun w ↦ calls (Tape.paid A p) (GInfo w),?_⟩
  intro Ω _ σ _
  refine ⟨joint ht,(joint_iff_finite _).mp (joint ht),?_⟩
  intro w r hf hg hr
  obtain ⟨ho,hc⟩ := paid_exact w hf hg p
  apply attains σ (Tape.paid A p) (GInfo w) (fun z ↦ distance A z r) (fun _ ↦ sqrt_nonneg _)
  · rw [ho]; exact (h w).1 r hr
  · rw [calls,hc]; exact (h w).2.2.2.trans_eq (by ring)

theorem sharp_measurable_full : ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (B.Lx/B.μx) (B.Ly/B.μy)) (B.Lxy / √(B.μx*B.μy))) →
    let Q := (restarts ε : ℝ) * Full.complexity B
    SmoothPrice B ε (Q/K) ∧
    ∀ (d : ℕ) (u : Pt d), ∃ (q : Rules d) (N : Full (V d) (V d) B → ℕ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ],
      JointRules (fun _ : Ω ↦ q) ∧ FiniteHistory (fun _ : Ω ↦ q) ∧
      ∀ (w : Full (V d) (V d) B) (r : Pt d), SaddleAt w.F r →
        Attains σ q (fullInfo w) (N w) (fun z ↦ distance B.params z r)
          (ε * distance B.params u r) (12 * Budgets.factor 4 * Q) := by
  obtain ⟨K,hK,h⟩ := sharp_full
  exact ⟨K,hK,fun B ε he hu hc ↦ ⟨(h B ε he hu hc).1,fun _ u ↦ measurable_full B he u⟩⟩

theorem sharp_measurable_G : ∃ K : ℝ, 0 < K ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (1+A.Lxx/A.μx) (1+A.Lyy/A.μy)) (A.Lxy / √(A.μx*A.μy))) →
    let Q := (restarts ε : ℝ) * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy
    SmoothPriceG A ε (Q/K) ∧
    ∀ (d : ℕ) (u : Pt d), ∃ (q : Rules d) (N : Instance (V d) (V d) A → ℕ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ],
      JointRules (fun _ : Ω ↦ q) ∧ FiniteHistory (fun _ : Ω ↦ q) ∧
      ∀ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx → w.g = quad A.μy →
        SaddleAt w.objective r → Attains σ q (GInfo w) (N w) (fun z ↦ distance A z r)
          (ε * distance A u r) (3 * Budgets.factor 4 * Q) := by
  obtain ⟨K,hK,h⟩ := sharp_G
  exact ⟨K,hK,fun A ε he hu hc ↦ ⟨(h A ε he hu hc).1,fun _ u ↦ measurable_G A he u⟩⟩

end Saddle.Hard.Sample

