import Saddle.SlidingBudgetTotals
import Saddle.SlideRate

/-!
# Restarted stochastic sliding with the nonlinear coupling

The analytic estimate here is derived from the execution relation for each stage.
No convergence or moment assumption on the intermediate outputs is needed.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Holder MeasureTheory
open scoped RealInnerProductSpace
variable {W U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {O : System W U} {M N c R ε : ℝ} {D : Bill}
variable {p q : TermData} {G : Link O X Y M N c D} {w : W}
  {f : Remainder X p} {g : Remainder Y q} {z : Energy.Pair X Y}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem sliding_stage (L : Layout G w f g) (hr : 0 < R)
    (hz : Solution G w f.val g.val z)
    {x y : Ω → Energy.Pair X Y} (h : Run μ (levelsAt L hr) x y)
    (hx : MemLp x 2 μ) (hi : (∫ ω, ‖x ω - z‖ ^ 2 ∂μ) ≤ R) :
    MemLp y 2 μ ∧ (∫ ω, ‖y ω - z‖ ^ 2 ∂μ) ≤ R / 2 := by
  obtain ⟨hy, hc, he⟩ := h.rate z hx hi
  refine ⟨hy, (half_radius L hr hz hy.aestronglyMeasurable hc ?_ le_rfl he).2⟩
  apply ae_of_all
  intro ω
  simp only [gap, pref, aff, one_smul, zero_smul, add_zero, zero_add, one_mul, weakGap]
  linarith

/-- Each execution starts from the actual output of the preceding stage. -/
def Restarts (μ : Measure Ω) (L : Layout G w f g) (hr : 0 < R)
    (S : ℕ) (x : ℕ → Ω → Energy.Pair X Y) :=
  ∀ s < S, Run μ (levelsAt L (rad_pos hr s)) (x s) (x (s + 1))

theorem sliding_accuracy (L : Layout G w f g) (he : 0 < ε) (hr : ε < R)
    (hz : Solution G w f.val g.val z)
    {x : ℕ → Ω → Energy.Pair X Y} (h : Restarts μ L (he.trans hr) (stages R ε) x)
    (hx : MemLp (x 0) 2 μ) (hi : (∫ ω, ‖x 0 ω - z‖ ^ 2 ∂μ) ≤ R) :
    MemLp (x (stages R ε)) 2 μ ∧ (∫ ω, ‖x (stages R ε) ω - z‖ ^ 2 ∂μ) ≤ ε := by
  have inv (s : ℕ) (hs : s ≤ stages R ε) :
      MemLp (x s) 2 μ ∧ (∫ ω, ‖x s ω - z‖ ^ 2 ∂μ) ≤ rad R s := by
    induction s with
    | zero => exact ⟨hx, by simpa [rad] using hi⟩
    | succ s ih =>
      rw [rad_succ]
      obtain ⟨ha, hb⟩ := ih (by omega)
      exact sliding_stage L (rad_pos (he.trans hr) s) hz (h s hs) ha hb
  obtain ⟨ha, hb⟩ := inv _ le_rfl
  exact ⟨ha, hb.trans (last_radius he hr).1⟩

set_option maxHeartbeats 800000 in
/-- Simultaneous guarantee with arbitrary zero or positive Hölder and variance data.
The sorted schedules have at most three retained pairs and may vary at each restart. -/
theorem sliding52 (G : Link O X Y M N c D) (w : W)
    (f : Remainder X p) (g : Remainder Y q) (he : 0 < ε) (hr : ε < R)
    (hz : Solution G w f.val g.val z) (u : Energy.Pair X Y) (hi : ‖u - z‖ ^ 2 ≤ R)
    (x : ℕ → Ω → Energy.Pair X Y) (hx : x 0 = fun _ ↦ u)
    (h : Restarts μ (blocks G w f g) (he.trans hr) (stages R ε) x) :
    let S := stages R ε
    let L := blocks G w f g
    (∫ ω, ‖x S ω - z‖ ^ 2 ∂μ) ≤ ε ∧
    (fCost L R ε : ℝ) ≤ 64 * factor * (S + order p R S + p.V / ε) ∧
    (gCost L R ε : ℝ) ≤ 64 * factor * (S + order q R S + q.V / ε) ∧
    (jointCost L R ε : ℝ) ≤ 128 * factor * ((1 + max M N + c) * S) := by
  intro S L
  have hm : MemLp (x 0) 2 μ := by rw [hx]; exact memLp_const _
  have hs : (∫ ω, ‖x 0 ω - z‖ ^ 2 ∂μ) ≤ R := by simpa [hx] using hi
  exact ⟨(sliding_accuracy L he hr hz h hm hs).2, separate_cost L he hr⟩

end Saddle.Stochastic.Sliding
