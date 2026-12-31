import Saddle.StochasticInner
import Saddle.HolderStage

/-! # The stage of Theorem 5.4 from the individual stochastic calls -/
noncomputable section
namespace Saddle.Stochastic
open Real Budgets Oracle Oracle.Trace Holder MeasureTheory Energy
open scoped Saddle.Oracle.Trace RealInnerProductSpace

variable {W U X Y : Type} [TopologicalSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {O : System W U} {D : Bill} {M N c n R r ε : ℝ} {G : Link O X Y M N c D}
  {p q : TermData} {w : W}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Remainder (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] (p : TermData) where
  val : X → ℝ
  grad : X → X
  data : Data val grad p.v p.H

variable {f : Remainder X p} {g : Remainder Y q} {z : Pair X Y}

theorem scalar_stage (hn : 1 ≤ n) (hr : 0 < r) {u v e : ℝ}
    (hu : u ≤ n*r/24) (hv : v ≤ n*r/24) (he : e ≤ r) :
    1 / 4 * e + 2 * ((steps n : ℝ) + 2) / 3 *
      ((4*u + 4*v) / (64*n^2) + r / (400*n) + r / (400*n)) ≤ 703/1440*r := by
  have hn' : 0 < n := by linarith
  have ht : (steps n : ℝ) + 2 ≤ 35 * n := by linarith [(step_count hn).2]
  let a := (4*(n*r/24) + 4*(n*r/24)) / (64*n^2) + r / (400*n) + r / (400*n)
  calc
    _ ≤ 1 / 4 * r + 2 * ((steps n : ℝ) + 2) / 3 * a := by unfold a; gcongr
    _ ≤ 1 / 4 * r + 2 * (35*n) / 3 * a := by
      have : 0 ≤ a := by unfold a; positivity
      gcongr
    _ = _ := by unfold a; field_simp; ring


open Saddle.Noisy (Draws Tape iterate)

def risk (z : Pair X Y) (u : Ω → X × Y) :=
  fun ω ↦ ‖(u ω).1 - z.fst‖ ^ 2 + ‖(u ω).2 - z.snd‖ ^ 2

def Ok (μ : Measure Ω) (m : MeasurableSpace Ω) (z : Pair X Y) (r : ℝ)
    (u : Ω → X × Y) :=
  StronglyMeasurable[m] u ∧ Integrable (risk z u) μ ∧ (∫ ω, risk z u ω ∂μ) ≤ r

structure StageDraws (μ : Measure Ω) (H : ℕ → MeasurableSpace Ω)
    (f : Remainder X p) (g : Remainder Y q) (r : ℝ) (a : Tape Ω X) (b : Tape Ω Y) : Prop where
  sub : ∀ j ≤ steps (nScale p q r), H j ≤ mΩ
  left : Draws μ H (steps (nScale p q r)) (batch p.V (nScale p q r) r) p.V f.grad a
  right : Draws μ H (steps (nScale p q r)) (batch q.V (nScale p q r) r) q.V g.grad b

def trajectory (p q : TermData) (r : ℝ) (P : Program U X Y) (o : Reply U)
    (a : Tape Ω X) (b : Tape Ω Y) (u : Ω → X × Y) :=
  let n := nScale p q r
  iterate (applyStep P o) a b (batch p.V n r) (batch q.V n r)
    (fun ω ↦ (u ω).1) (fun ω ↦ (u ω).2)

def runStage (p q : TermData) (r : ℝ) (P : Program U X Y) (o : Reply U)
    (a : Tape Ω X) (b : Tape Ω Y) (u : Ω → X × Y) :=
  let out := trajectory p q r P o a b u (steps (nScale p q r))
  fun ω ↦ ((out ω).b,(out ω).y)

variable {a : Tape Ω X} {b : Tape Ω Y} {P : Program U X Y} {H : ℕ → MeasurableSpace Ω}

theorem stage (hz : Solution G w f.val g.val z) (hO : ∀ i, Continuous (O w i))
    (hr : 0 < r) (hP : Solver G (nScale p q r) P) (hd : StageDraws μ H f g r a b)
    {u : Ω → X × Y} (hi : Ok μ (H 0) z r u) :
    Ok μ (H (steps (nScale p q r))) z (703 / 1440 * r) (runStage p q r P (O w) a b u) := by
  let n := nScale p q r
  let B := 64*n^2
  have hn : 1 ≤ n := nScale_one p q r
  have hn' : 0 < n := by linarith
  have hB : 0 < B := by unfold B; positivity
  let F := hz.problem p q f.data g.data hr
  have hf : Ready G w B F := hz.problem_parameters p q f.data g.data hr
  have ht := Noisy.execute (F := F) hd.left hd.right hd.sub (hP.correct hO hf)
    hi.1.fst hi.1.snd hi.2.1
  obtain ⟨hI,hE⟩ := ht.1.contraction hB (Nat.le_ceil _)
  have hc : Continuous (fun t : State X Y ↦ (t.b,t.y)) := by fun_prop
  refine ⟨hc.comp_stronglyMeasurable (ht.2 _ le_rfl),hI,hE.trans ?_⟩
  exact scalar_stage hn hr (batch_bounds hn hr p.var).2.1
    (batch_bounds hn hr q.var).2.1 hi.2.2

end Saddle.Stochastic
