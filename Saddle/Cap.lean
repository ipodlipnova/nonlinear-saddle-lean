import Saddle.Joint

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


open scoped ENNReal
local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩
variable {B : Shape} {X Ω : Type} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Ω → Tree (V d)} {w : X → Full (V d) (V d) B}

/-- A fixed-horizon law, with measurable replies but no topology on the space of objectives. -/
structure HardLaw (d T : ℕ) (B : Shape) (ε : ℝ) (μ : Measure X) where
  task : X → Full (V d) (V d) B
  center : X → Pt d
  saddle : ∀ x, SaddleAt (task x).F (center x)
  positive : ∀ x, 0 < distance B.params 0 (center x)
  obs : Measurable (fun z : X × Pt d ↦ (task z.1).reply z.2)
  point : Measurable center
  fail : ∀ p : Tree (V d), BorelRules (fun _ : Unit ↦ p) →
    99/100 ≤ μ.real {x | 11/10 * (ε*distance B.params 0 (center x)) <
      capErr (task x) (center x) p T}

theorem HardLaw.charge {μ : Measure X} [IsProbabilityMeasure μ]
    (D : HardLaw d T B ε μ) (he : 0 < ε) :
    JointRequired B ε (((T:ℝ)+1)/32) := by
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hm hp
  have hr : Measurable (fun x ↦ ε*distance B.params 0 (D.center x)) :=
    measurable_const.mul (dist_pair (u:=fun _ : X ↦ (0 : Pt d)) B.params measurable_const D.point)
  obtain ⟨x,hx⟩ := Stopping.expected_lower (μ:=μ) (σ:=σ) (T:=T) hr
    (fun x ↦ mul_pos he (D.positive x)) (error_measurable hm D.obs D.point)
    (finite_measurable hm D.obs D.point T) (cost_measurable hm D.obs)
    (fun ω ↦ D.fail (P ω) (hm.fixSeed ω))
    (fun z hz ↦ (trunc_result (T:=T) (D.task z.1) (P z.2) (D.center z.1)).trans (if_pos hz))
    (fun x ↦ (hp (D.task x) (D.center x) (D.saddle x)).2.2)
  exact ⟨D.task x,hx⟩

/-- See fixed_bilinear in CappedTree for the construction of this law. -/
def FixedBilinear := ∀ B : Shape, 2 ≤ zval B → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
  ∃ (d : ℕ) (X : Type) (_ : MeasurableSpace X) (μ : Measure X),
    IsProbabilityMeasure μ ∧
    Nonempty (HardLaw d (Quadratic.budget (Quadratic.bilinear (zval B)) ε) (tight B) ε μ)

theorem tight_of_fixed (h : FixedBilinear) : TightCase := by
  refine ⟨256, by norm_num, ?_⟩
  intro B hc ε he hu
  obtain ⟨d,X,m,μ,hμ,⟨D⟩⟩ := h B hc ε he hu
  apply (D.charge he).reduce
  linarith only [Quadratic.bilinear_budget (show 0 < zval B by linarith) he hu]

end Sample
end Saddle.Hard
