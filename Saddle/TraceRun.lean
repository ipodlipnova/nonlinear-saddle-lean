import Saddle.TraceHistory
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]

namespace Tape

/-- Compose two known free gradient oracles into the decision rule. -/
def paid (A : Params) : Tree (V d) → Tree (V d)
  | .done z => .done z
  | .ask i z k =>
    if i = 2 then .ask 2 z (fun v ↦ paid A (k v))
    else paid A (k (if i = 0 then pair (A.μx • z.fst) 0 else pair 0 (A.μy • z.snd)))

theorem regular_paid (A : Params) {p : S → Tree (V d)} (hp : Regular p) :
    Regular (fun a ↦ paid A (p a)) := by
  induction hp with
  | done f hf => exact .done _ hf
  | @ask T _ i z k hz _ ih =>
    by_cases h : i = 2
    · simp only [paid,if_pos h]
      exact .ask 2 z (fun a ↦ paid A (k a)) hz ih
    · simp only [paid,if_neg h]
      have hv : Continuous (fun a : T ↦ if i = 0 then pair (A.μx • (z a).fst) (0:V d)
          else pair 0 (A.μy • (z a).snd)) := by
        by_cases hi : i = 0 <;> simp only [hi,if_true,if_false] <;> unfold pair <;> fun_prop
      exact ih.pre (continuous_id.prodMk hv)

theorem paid_exact (w : Instance (V d) (V d) A) (hf : w.f = quad A.μx)
    (hg : w.g = quad A.μy) (p : Tree (V d)) :
    let o := Instance.oracle A w
    (paid A p).run (fun _ z ↦ (GInfo w z).2) = p.run o ∧
    (paid A p).total (fun z ↦ (GInfo w z).2) = p.count o 2 := by
  have hx (x : V d) : w.df x = A.μx • x := (w.grad_f x).unique (hf.symm ▸ quad_grad A.μx x)
  have hy (y : V d) : w.dg y = A.μy • y := (w.grad_g y).unique (hg.symm ▸ quad_grad A.μy y)
  dsimp only
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask i z k ih =>
    by_cases hi : i = 2
    · subst i
      rw [paid,if_pos rfl,Plan.run,Plan.total,Plan.run,Plan.count,if_pos rfl]
      have h := ih ((GInfo w z).2)
      exact ⟨h.1, congrArg (1 + ·) h.2⟩
    · have he : Instance.oracle A w i z =
          (if i = 0 then pair (A.μx • z.fst) 0 else pair 0 (A.μy • z.snd)) := by
        fin_cases i
        · rw [← hx];rfl
        · rw [← hy];rfl
        · exact (hi rfl).elim
      rw [paid,if_neg hi,Plan.run,Plan.count,if_neg (Ne.symm hi),zero_add,he]
      exact ih _

def calls (p : Tree (V d)) (o : Access d) := p.total (fun z ↦ (o z).2)

def view (p : Tree (V d)) (o : Access d) (t : ℕ) :=
  resume p ((policy p).logbook o t)

theorem play (p : Tree (V d)) (o : Access d) (t : ℕ) :
    (view p o t).run (fun _ z ↦ (o z).2) = p.run (fun _ z ↦ (o z).2) ∧
    calls (view p o t) o = calls p o - t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have he : view p o (t+1) =
        step (o (nextQuery (view p o t))).2 (view p o t) := rfl
    rw [he]
    generalize view p o t = q at *
    cases q <;> simp only [nextQuery,step,calls,Plan.run,Plan.total] at ih ⊢
    all_goals exact ⟨ih.1,by omega⟩

theorem stop_iff (p : Tree (V d)) (o : Access d) (t : ℕ) :
    (policy p).halt ((policy p).logbook o t) = true ↔ calls p o ≤ t := by
  change halted (view p o t) = true ↔ _
  have h := (play p o t).2
  generalize view p o t = q at *
  rw [← Nat.sub_eq_zero_iff_le,← h]
  cases q <;> simp [halted,calls,Plan.total]

theorem first (p : Tree (V d)) (o : Access d) : (policy p).first o (calls p o) := by
  refine ⟨(stop_iff p o _).2 le_rfl,fun j hj ↦ ?_⟩
  exact Bool.eq_false_iff.mpr (fun h ↦ hj.not_ge ((stop_iff p o j).1 h))

theorem output (p : Tree (V d)) (o : Access d) :
    (policy p).out ((policy p).logbook o (calls p o)) = p.run (fun _ z ↦ (o z).2) := by
  change result (view p o (calls p o)) = _
  have h := (play p o (calls p o)).1
  have he : halted (view p o (calls p o)) = true := (first p o).1
  generalize view p o (calls p o) = q at *
  cases q with
  | done => exact h
  | ask => contradiction
end Tape

end Saddle.Hard.Sample

