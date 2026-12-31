import Saddle.Policy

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

theorem average_ae {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E : Set (X × Ω)} (hE : MeasurableSet E)
    (hard : ∀ᵐ ω ∂σ, 99/100 ≤ μ.real {x | (x,ω) ∈ E}) : 99/100 ≤ (μ.prod σ).real E := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (μ.prod σ) E)).mp
  rw [Measure.prod_apply_symm hE]
  calc
    _ = ∫⁻ _ : Ω, ENNReal.ofReal (99/100) ∂σ := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hard] with ω h
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr h

/-- On a finite family one can intersect the per-instance almost-sure events.
No termination on a virtual transcript is required. -/
theorem capped_lower (P : Ω → Rules d) (N : World d → Ω → ℕ)
    (O : World d → Access d) (ρ : World d → Pt d → ℝ) (r : World d → ℝ) (hr : ∀ u, 0 < r u)
    (h : ∀ u, Succeeds P σ (O u) (N u) (ρ u) (r u))
    (hard : ∀ p : Rules d, 99/100 ≤ (law d).real
      {u | 11/10 * r u < ρ u (p.predict T (p.logbook (O u) T))}) :
    ∃ u, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N u ω : ℝ≥0∞) ∂σ := by
  let e := fun z : World d × Ω ↦ ρ z.1
    ((P z.2).out ((P z.2).logbook (O z.1) (N z.1 z.2)))
  let E := {z : World d × Ω | 11/10 * r z.1 < e z} ∪ {z | T < N z.1 z.2}
  have hm : Measurable e := measurable_from_prod_countable_right (fun u ↦ (h u).2.1)
  have hn : Measurable (fun z : World d × Ω ↦ N z.1 z.2) :=
    measurable_from_prod_countable_right (fun u ↦ (h u).1)
  have ht : Measurable (fun z : World d × Ω ↦ 11/10 * r z.1) :=
    measurable_const.mul ((measurable_of_countable r).comp measurable_fst)
  have hE : MeasurableSet E := (measurableSet_lt ht hm).union (measurableSet_lt measurable_const hn)
  have hl : 99/100 ≤ ((law d).prod σ).real E := by
    apply average_ae hE
    have ha : ∀ᵐ ω ∂σ, ∀ u, (P ω).first (O u) (N u ω) :=
      ae_all_iff.mpr (fun u ↦ (h u).2.2.1)
    filter_upwards [ha] with ω hw
    apply (hard (P ω)).trans
    refine measureReal_mono ?_
    intro u hu
    by_cases hT : N u ω ≤ T
    · left
      simp only [Set.mem_ofPred_eq,Rules.predict_eq _ _ (hw u) hT] at hu
      exact hu
    · exact Or.inr (lt_of_not_ge hT)
  by_contra! hlow
  have hh : ((law d).prod σ).real E ≤ 19/20+1/32 := by
    apply Stopping.product_upper hE (by norm_num)
    intro u
    let A := {ω | 11/10 * r u < e (u,ω)}
    let C := {ω | T < N u ω}
    have h1 : σ.real A ≤ 19/20 :=
      le_of_not_gt fun h' ↦ Stopping.violates_all (hr u)
        (h u).2.1 h' (h u).2.2.2
    have h2 : σ.real C ≤ 1/32 :=
      Stopping.overrun (measurableSet_lt measurable_const (h u).1) (hlow u)
    exact (measureReal_union_le A C).trans (add_le_add h1 h2)
  linarith

theorem Distribution.almost (D : Distribution d T B ε) (he : 0 < ε)
    (P : Ω → Rules d) (N : World d → Ω → ℕ)
    (h : ∀ u, Succeeds P σ (fullInfo (D.w u)) (N u)
      (fun z ↦ distance B.params z (D.r u)) (ε * distance B.params 0 (D.r u))) :
    ∃ u, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N u ω : ℝ≥0∞) ∂σ := by
  apply capped_lower P N (fun u ↦ fullInfo (D.w u)) (fun u z ↦ distance B.params z (D.r u))
    (fun u ↦ ε*distance B.params 0 (D.r u)) (fun u ↦ mul_pos he (D.pos u)) h
  intro p
  simp only [Rules.actual]
  exact D.failure p.ask (p.predict T)
end Sample
end Saddle.Hard
