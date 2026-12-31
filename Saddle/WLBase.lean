import Saddle.MaxForm
import Saddle.BandPaper

/-! Fixed positive Euclidean starting radii for the lower bound. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Resisting Saddle.Oracle Saddle.Simulation
open scoped ENNReal
variable {X : Type} [MeasurableSpace X]
local instance WLBaseMS (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance WLBaseBS (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

/-- All instances have the same known initial radius. Only the output metric
changes. Values and both partial gradients remain observable. -/
structure RadiusLaw (d T : ℕ) (B : Shape) (ε r : ℝ) (μ : Measure X) where
  task : X → Full (V d) (V d) B
  center : X → Pt d
  saddle : ∀ x, SaddleAt (task x).F (center x)
  smooth : ∀ x, SmoothPayoff (task x).F
  radius : ∀ x, ‖center x‖ = r
  obs : Measurable (fun z : X × Pt d ↦ fullInfo (task z.1) z.2)
  point : Measurable center
  bad : ∀ p : Rules d, JointRules (fun _ : Unit ↦ p) →
    99/100 ≤ μ.real {x | 11/10 * (ε*r) <
      ‖p.predict T (p.logbook (fullInfo (task x)) T) - center x‖}

/-- The radius may subsequently be changed by isotropic dilation. -/
def HasRadius (B : Shape) (ε : ℝ) (T : ℕ) : Prop :=
  ∃ (d : ℕ) (r : ℝ), 0 < r ∧ ∃ (X : Type) (_ : MeasurableSpace X)
    (μ : Measure X) (_ : IsProbabilityMeasure μ), Nonempty (RadiusLaw d T B ε r μ)

end Saddle.Hard.Sample
