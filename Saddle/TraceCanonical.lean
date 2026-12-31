import Saddle.TraceMain
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]
local instance TraceCanonMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance TraceCanonBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Rules
def stops (p : Rules d) (o : Access d) (n : ℕ) := p.halt (p.logbook o n) = true

/-- An arbitrary zero on the nonterminating set. -/
theorem exists_index (p : Rules d) (o : Access d) :
    ∃ n, p.stops o n ∨ ¬∃ j, p.stops o j := by
  by_cases h : ∃ n, p.stops o n
  · obtain ⟨n,hn⟩ := h;exact ⟨n,Or.inl hn⟩
  · exact ⟨0,Or.inr h⟩

def index (p : Rules d) (o : Access d) : ℕ := by
  classical
  exact Nat.find (p.exists_index o)

theorem index_first {p : Rules d} {o : Access d} (h : ∃ n, p.stops o n) :
    p.first o (p.index o) := by
  classical
  refine ⟨(Nat.find_spec (p.exists_index o)).resolve_right (not_not.mpr h),?_⟩
  intro j hj
  exact Bool.eq_false_iff.mpr fun e ↦ Nat.find_min (p.exists_index o) hj (Or.inl e)

theorem index_unique {p : Rules d} {o : Access d} {n : ℕ} (h : p.first o n) :
    p.index o = n := by
  have hh := index_first (p := p) (o := o) ⟨n,h.1⟩
  rcases lt_trichotomy (p.index o) n with e|e|e
  · exact False.elim (Bool.noConfusion (hh.1.symm.trans (h.2 _ e)))
  · exact e
  · exact False.elim (Bool.noConfusion (h.1.symm.trans (hh.2 _ e)))

theorem index_zero {p : Rules d} {o : Access d} (h : ¬∃ n, p.stops o n) :
    p.index o = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (p.exists_index o) (m := 0) (Or.inr h))
end Rules

variable {P : Ω → Rules d} {o : Access d}

theorem JointRules.fixedBooks (hp : JointRules P) (ho : Measurable o) (n : ℕ) :
    Records (fun ω ↦ (P ω).logbook o n) := by
  induction n with
  | zero => exact .empty
  | succ n ih =>
    have h := (hp _ id _ measurable_id ih).1
    exact .cons (h.prodMk (ho.comp h)) ih

theorem JointRules.index (hp : JointRules P) (ho : Measurable o) :
    Measurable (fun ω ↦ (P ω).index o) := by
  classical
  have hm (n : ℕ) : MeasurableSet {ω | (P ω).stops o n} :=
    measurableSet_eq_fun (hp _ id _ measurable_id (hp.fixedBooks ho n)).2.1 measurable_const
  have he : MeasurableSet {ω | ∃ n, (P ω).stops o n} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hm
  exact measurable_find (fun ω ↦ (P ω).exists_index o) (fun n ↦ (hm n).union he.compl)

theorem JointRules.stopped (hp : JointRules P) (ho : Measurable o) :
    Measurable (fun ω ↦ (P ω).out ((P ω).logbook o ((P ω).index o))) := by
  have h : Measurable (fun z : Ω × ℕ ↦ (P z.1).out ((P z.1).logbook o z.2)) :=
    measurable_from_prod_countable_left fun n ↦
      (hp _ id _ measurable_id (hp.fixedBooks ho n)).2.2
  exact h.comp (measurable_id.prodMk (hp.index ho))

/-- The termination and accuracy requirements of the paper. -/
def Criterion (P : Ω → Rules d) (σ : Measure Ω) (o : Access d) (ρ : Pt d → ℝ) (r : ℝ) :=
  (∀ᵐ ω ∂σ, ∃ n, (P ω).stops o n) ∧
  Stopping.MeetsOne σ r (fun ω ↦ ρ ((P ω).out ((P ω).logbook o ((P ω).index o))))

omit [IsProbabilityMeasure σ] in
theorem criterion_iff {ρ : Pt d → ℝ} {r : ℝ} (hp : JointRules P) (ho : Measurable o)
    (he : Measurable ρ) :
    Criterion P σ o ρ r ↔ Succeeds P σ o (fun ω ↦ (P ω).index o) ρ r := by
  constructor
  · intro h
    exact ⟨hp.index ho, he.comp (hp.stopped ho),h.1.mono fun _ hw ↦ Rules.index_first hw,h.2⟩
  · intro h
    exact ⟨h.2.2.1.mono fun ω hw ↦ ⟨_,hw.1⟩,h.2.2.2⟩

omit [IsProbabilityMeasure σ] in
theorem index_cost {N : Ω → ℕ} (h : ∀ᵐ ω ∂σ, (P ω).first o (N ω)) :
    (∫⁻ ω, ((P ω).index o : ℝ≥0∞) ∂σ) = ∫⁻ ω, (N ω : ℝ≥0∞) ∂σ :=
  lintegral_congr_ae (h.mono fun _ hw ↦ congrArg Nat.cast (Rules.index_unique hw))

end Saddle.Hard.Sample

