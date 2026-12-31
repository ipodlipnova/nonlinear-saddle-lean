import Saddle.TracePrice
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {A : Params}

namespace Multi
variable {P : Method Ω d} {o : Feed d} {j : Oracle.Id}
    {x : Memory Ω d} {n : ℕ} {z : Pt d}

theorem finite_time (h : Finishes P j o x n z) : ∃ t, stopsAt P o x t := by
  induction h with
  | stop hh => exact ⟨0,hh⟩
  | ask _ _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t+1,ht⟩

theorem Finishes.unique (h : Finishes P j o x n z) {n' : ℕ} {z' : Pt d}
    (h' : Finishes P j o x n' z') : n = n' ∧ z = z' := by
  induction h generalizing n' z' with
  | stop h =>
    cases h' with
    | stop => exact ⟨rfl,rfl⟩
    | ask he => simp [h] at he
  | ask h _ ih =>
    cases h' with
    | stop he => simp [h] at he
    | ask _ h' =>
      obtain ⟨he,hz⟩ := ih h'
      exact ⟨congrArg (_ + ·) he,hz⟩

theorem first_run {ω : Ω} (h : Finishes P j o (start ω) n z) :
    (∃ t, stopsAt P o (start ω) t) ∧ callsAt P o j ω = n ∧ answerAt P o ω = z :=
  ⟨finite_time h,(actual P o j ω (finite_time h)).unique h⟩

open Saddle.Budgets

/-- All three real counters are computed from the same first stopping time in the
very class of measured algorithms used in the three lower bounds. -/
theorem first_separate (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pt d) :
    ∃ l : List Oracle.Id, (l.count 0 : ℝ) ≤ restarts ε * (Budgets.factor 4 * √(A.Lf/A.μx)) ∧
      (l.count 1 : ℝ) ≤ restarts ε * (Budgets.factor 4 * √(A.Lg/A.μy)) ∧
      (l.count 2 : ℝ) ≤ restarts ε *
        (3*Budgets.factor 4 * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω], ∃ P : Method Ω d,
      ∀ (σ : Measure Ω) [IsProbabilityMeasure σ] (w : Instance (V d) (V d) A) (r : Pt d),
      SaddleAt w.objective r →
      (∀ ω, (∃ t, stopsAt P (info w) (start ω) t) ∧
        (∀ i, callsAt P (info w) i ω = l.count i) ∧
        distance A (answerAt P (info w) ω) r ≤ ε * distance A u r) ∧
      AllThree σ (ε*distance A u r) (fun ω ↦ distance A (answerAt P (info w) ω) r) := by
  obtain ⟨l,p,h,_,_,hf,hg,hG,hp⟩ := paper_separate A hε u
  refine ⟨l,hf,hg,hG,?_⟩
  intro Ω _
  refine ⟨compile Ω h,?_⟩
  intro σ _ w r hr
  obtain ⟨z,hz,ha,hf'⟩ := hp Ω σ w r hr
  have he (ω : Ω) := (first_run (hf' ω 0)).2.2
  exact ⟨fun ω ↦ ⟨(first_run (hf' ω 0)).1,fun i ↦ (first_run (hf' ω i)).2.1,
    by rw [he]; exact hz⟩,by simp only [he]; exact ha⟩

end Multi
end Saddle.Hard.Sample
