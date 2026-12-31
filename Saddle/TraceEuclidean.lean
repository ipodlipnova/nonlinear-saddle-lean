import Saddle.TracePaid
noncomputable section
namespace Saddle.Oracle.Trace.Finite
open Saddle.Energy Real MeasureTheory Saddle.Budgets Saddle.Hard.Sample
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- Theorem 2.2, including joint measurability on all histories in any two dimensions. -/
theorem separate (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Implements p ∧ ∀ w : Instance X Y A,
      let o := Instance.oracle A w
      (∀ r, SaddleAt w.objective r → distance A (p.run o) r ≤ ε * distance A u r) ∧
      (p.count o 0 : ℝ) ≤ restarts ε * (factor 4 * √(A.Lf/A.μx)) ∧
      (p.count o 1 : ℝ) ≤ restarts ε * (factor 4 * √(A.Lg/A.μy)) ∧
      (p.count o 2 : ℝ) ≤ restarts ε *
        (3 * factor 4 * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy) := by
  obtain ⟨p,hp,h⟩ := Separate.simultaneous A hε u
  exact ⟨p,implements hp,h⟩

/-- All labels have the same unit price for a full gradient. -/
theorem full (B : Shape) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Implements p ∧ ∀ w : Full X Y B,
      let z := p.run (fun _ ↦ w.reply)
      (∀ r, SaddleAt w.F r → distance B.params z r ≤ ε * distance B.params u r) ∧
      (p.total w.reply : ℝ) ≤ restarts ε * (12 * factor 4 * Full.complexity B) := by
  obtain ⟨p,hp,h⟩ := Joint.upper B hε u
  exact ⟨p,implements hp,h⟩

/-- Only the signed coupling gradient is supplied on the known-quadratic subclass. -/
theorem coupling (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Implements p ∧ ∀ w : Instance X Y A,
      w.f = quad A.μx → w.g = quad A.μy →
      let o := Instance.oracle A w 2
      let z := p.run (fun _ ↦ o)
      (∀ r, SaddleAt w.objective r → distance A z r ≤ ε * distance A u r) ∧
      (p.total o : ℝ) ≤ restarts ε *
        (3 * factor 4 * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy) := by
  obtain ⟨p,hp,h⟩ := Separate.simultaneous A hε u
  refine ⟨paid A p,implements (regular_paid A hp),?_⟩
  intro w hf hg
  obtain ⟨ho,hc⟩ := paid_exact w hf hg p
  dsimp only
  rw [ho,hc]
  exact ⟨(h w).1,(h w).2.2.2⟩

end Saddle.Oracle.Trace.Finite
