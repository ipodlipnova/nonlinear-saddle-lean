import Saddle.TraceProductRun
noncomputable section
namespace Saddle.Oracle.Trace.Finite
open Saddle.Energy Real MeasureTheory Saddle.Budgets Saddle.Hard.Sample
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {S : Type} [TopologicalSpace S] {A : Params}

/-- Compose two known free gradient oracles into the decision rule. -/
def paid (A : Params) : Plan (Pair X Y) (Pair X Y) → Plan (Pair X Y) (Pair X Y)
  | .done z => .done z
  | .ask i z k =>
    if i = 2 then .ask 2 z (fun v ↦ paid A (k v))
    else paid A (k (if i = 0 then pair (A.μx • z.fst) 0 else pair 0 (A.μy • z.snd)))

omit [CompleteSpace X] [CompleteSpace Y] in
theorem regular_paid (A : Params) {p : S → Plan (Pair X Y) (Pair X Y)} (hp : Regular p) :
    Regular (fun a ↦ paid A (p a)) := by
  induction hp with
  | done f hf => exact .done _ hf
  | @ask T _ i z k hz _ ih =>
    by_cases h : i = 2
    · simp only [paid,if_pos h]
      exact .ask 2 z (fun a ↦ paid A (k a)) hz ih
    · simp only [paid,if_neg h]
      have hv : Continuous (fun a : T ↦ if i = 0 then pair (A.μx • (z a).fst) (0:Y)
          else pair 0 (A.μy • (z a).snd)) := by
        by_cases hi : i = 0 <;> simp only [hi,if_true,if_false] <;> unfold pair <;> fun_prop
      exact ih.pre (continuous_id.prodMk hv)

theorem paid_exact (w : Instance X Y A) (hf : w.f = quad A.μx)
    (hg : w.g = quad A.μy) (p : Plan (Pair X Y) (Pair X Y)) :
    let o := Instance.oracle A w
    (paid A p).run (fun _ ↦ Instance.oracle A w 2) = p.run o ∧
    (paid A p).total (Instance.oracle A w 2) = p.count o 2 := by
  have hx (x : X) : w.df x = A.μx • x := (w.grad_f x).unique (hf.symm ▸ quad_grad A.μx x)
  have hy (y : Y) : w.dg y = A.μy • y := (w.grad_g y).unique (hg.symm ▸ quad_grad A.μy y)
  dsimp only
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask i z k ih =>
    by_cases hi : i = 2
    · subst i
      rw [paid,if_pos rfl,Plan.run,Plan.total,Plan.run,Plan.count,if_pos rfl]
      have h := ih ((Instance.oracle A w 2 z))
      exact ⟨h.1, congrArg (1 + ·) h.2⟩
    · have he : Instance.oracle A w i z =
          (if i = 0 then pair (A.μx • z.fst) 0 else pair 0 (A.μy • z.snd)) := by
        fin_cases i
        · rw [← hx];rfl
        · rw [← hy];rfl
        · exact (hi rfl).elim
      rw [paid,if_neg hi,Plan.run,Plan.count,if_neg (Ne.symm hi),zero_add,he]
      exact ih _

end Saddle.Oracle.Trace.Finite
