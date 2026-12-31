import Saddle.CappedTree

noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
local instance (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩
variable {D T : ℕ} {p : Rules D}

/-- Jointly measurable decisions, unbounded queries, exact values and both derivatives.
The first stop is finite almost surely on every instance. -/
theorem all_history : ∃ L : ℝ, 0 < L ∧
    ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
      BorelPrice B ε (Full.complexity B * multiplier B ε / L) :=
  all_history_of_edge Rotation.fixed_info

theorem all_G : ∃ L : ℝ, 0 < L ∧
    ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    BorelPriceG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/L) :=
  all_G_of_edge Rotation.fixed_info

theorem gradient_all : ∃ L : ℝ, 0 < L ∧
    ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
      JointRequired B ε (Full.complexity B * multiplier B ε / L) :=
  conditional_completion tight_case

theorem gradient_G : ∃ L : ℝ, 0 < L ∧
    ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    JointRequiredG A ε (Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε/L) :=
  conditional_G tight_case

theorem full_random_bound : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let a := B.Lx/B.μx
    let b := B.Ly/B.μy
    let c := B.Lxy/√(B.μx*B.μy)
    let factor := if 4 ≤ max (max a b) c then 2*log (1/ε) else 1
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d) (N : Full (V d) (V d) B → Ω → ℕ), JointRules P →
      (∀ w r, SaddleAt w.F r → Succeeds P σ (fun z ↦ (w.F z.fst z.snd,w.reply z))
        (N w) (fun z ↦ distance B.params z r) (ε*distance B.params 0 r)) →
      ∃ w, ENNReal.ofReal (√(a+b+c*√(a*b)+c^2)*factor/L) < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ :=
  all_history

theorem G_random_bound : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    let c := A.Lxy/√(A.μx*A.μy)
    let X := A.Lxx/A.μx
    let Y := A.Lyy/A.μy
    let factor := if 4 ≤ max (max (1+X) (1+Y)) c then 2*log (1/ε) else 1
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Ω → Rules d) (N : Instance (V d) (V d) A → Ω → ℕ), JointRules P →
      (∀ w r, w.f = quad A.μx → w.g = quad A.μy → SaddleAt w.objective r →
        Succeeds P σ (fun z ↦ (w.G z.fst z.snd,pair (w.gx z.fst z.snd) (w.gy z.fst z.snd)))
          (N w) (fun z ↦ distance A z r) (ε*distance A 0 r)) →
      ∃ w, w.f = quad A.μx ∧ w.g = quad A.μy ∧
        ENNReal.ofReal ((1+√(max X Y)+c+√(A.Lxy*√(A.Lxx*A.Lyy)/(A.μx*A.μy))) * factor/L) <
          ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ :=
  all_G
end Saddle.Hard.Sample

