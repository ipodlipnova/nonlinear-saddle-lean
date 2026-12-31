import Saddle.SlidingBudgetTheorem
import Saddle.HolderTheorem

/-! # Sliding guarantee for the original weighted accuracy -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Holder MeasureTheory Real
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
variable {A : Params} {p q : TermData} {R ε : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1300000 in
/-- Each execution uses actual rounded levels for the current radius. The terminal
expected squared distance is in the physical coordinates of equation (5.1). -/
theorem sliding52_original (G : Raw X Y A) (f : Remainder X p) (g : Remainder Y q)
    (he : 0 < ε) (hr : ε < R) (u z : Energy.Pair X Y) (hz : SaddleAt (G.value f.val g.val) z)
    (hi : distance A u z ^ 2 ≤ R) (x : ℕ → Ω → Energy.Pair X Y) (hx : x 0 = fun _ ↦ toScaled A u)
    (h : Restarts μ (blocks (Instance.link A) G.lift (normalized f A.hx) (normalized g A.hy))
      (he.trans hr) (stages R ε) x) :
    let S := stages R ε
    let P := normalize p A.μx A.hx
    let Q := normalize q A.μy A.hy
    let L := blocks (Instance.link A) G.lift (normalized f A.hx) (normalized g A.hy)
    (∫ ω, distance A (fromScaled A (x S ω)) z ^ 2 ∂μ) ≤ ε ∧
    (fCost L R ε : ℝ) ≤ 64 * factor * (S + order P R S + (p.V / A.μx) / ε) ∧
    (gCost L R ε : ℝ) ≤ 64 * factor * (S + order Q R S + (q.V / A.μy) / ε) ∧
    (jointCost L R ε : ℝ) ≤ 128 * factor *
      ((1 + max (A.Lxx / A.μx) (A.Lyy / A.μy) + A.Lxy / √(A.μx * A.μy)) * S) := by
  intro S P Q L
  obtain ⟨z', hz', _⟩ := solution_exists (Instance.link A) G.lift
    (normalized f A.hx).data.lower (normalized g A.hy).data.lower
  have heq : z = fromScaled A z' :=
    (G.original_strict (p := f.val) (q := g.val) hz').unique.2 z hz
  rw [heq, ← distance_scaled, round_trip] at hi
  rw [heq]
  simp_rw [← distance_scaled, round_trip]
  exact sliding52 (Instance.link A) G.lift (normalized f A.hx) (normalized g A.hy)
    he hr hz' (toScaled A u) hi x hx h

end Saddle.Stochastic.Sliding
