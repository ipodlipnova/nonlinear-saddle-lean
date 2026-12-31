import Saddle.Information

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Saddle.Hard.Axis
open scoped ENNReal
variable {B : Shape} {A : Params}
variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]

local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {P : Ω → Rules d} {O : X → Access d}

/-- Input needed from a continuous distribution of hard tasks. -/
structure HistoryLaw (d T : ℕ) (B : Shape) (ε : ℝ) (μ : Measure X) where
  task : X → Full (V d) (V d) B
  center : X → Pt d
  saddle : ∀ x, SaddleAt (task x).F (center x)
  smooth : ∀ x, SmoothPayoff (task x).F
  positive : ∀ x, 0 < distance B.params 0 (center x)
  obs : Measurable (fun z : X × Pt d ↦ fullInfo (task z.1) z.2)
  point : Measurable center
  bad : ∀ p : Rules d, JointRules (fun _ : Unit ↦ p) →
    99/100 ≤ μ.real {x | 11/10 * (ε*distance B.params 0 (center x)) <
      distance B.params (p.predict T (p.logbook (fullInfo (task x)) T)) (center x)}

variable {μ : Measure X}
def HistoryLaw.badUntil (D : HistoryLaw d T B ε μ) (P : Ω → Rules d) :=
  {z : X × Ω | ∀ n : ℕ, n ≤ T → (P z.2).first (fullInfo (D.task z.1)) n →
    11/10 * (ε*distance B.params 0 (D.center z.1)) <
    distance B.params ((P z.2).out ((P z.2).logbook (fullInfo (D.task z.1)) n)) (D.center z.1)}

theorem HistoryLaw.event (D : HistoryLaw d T B ε μ) (hp : JointRules P) :
    MeasurableSet (D.badUntil P) := by
  unfold badUntil
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun n ↦ MeasurableSet.iInter (fun hn ↦ ?_))
  have hr : Measurable (fun z : X × Ω ↦ 11/10*(ε*distance B.params 0 (D.center z.1))) :=
    measurable_const.mul (measurable_const.mul
      (dist_pair (u:=fun _ : X × Ω ↦ (0:Pt d)) B.params measurable_const
        (D.point.comp measurable_fst)))
  have hh := hp.first (O:=fun x ↦ fullInfo (D.task x)) D.obs n
  have hv := (hp _ Prod.snd _ measurable_snd
    (hp.books (O:=fun x ↦ fullInfo (D.task x)) D.obs n)).2.2
  have hu := measurableSet_lt hr (dist_pair B.params hv (D.point.comp measurable_fst))
  convert hh.compl.union hu using 1
  ext z
  exact imp_iff_not_or

variable [IsProbabilityMeasure μ]
theorem HistoryLaw.high (D : HistoryLaw d T B ε μ) (hp : JointRules P) :
    99/100 ≤ (μ.prod σ).real (D.badUntil P) := by
  apply Stopping.product_lower (D.event hp)
  intro ω
  refine (D.bad (P ω) (hp.fixed ω)).trans (measureReal_mono ?_)
  intro x hx n hn hh
  simp only [Set.mem_ofPred_eq,Rules.predict_eq _ _ hh hn] at hx
  exact hx

theorem HistoryLaw.expected (D : HistoryLaw d T B ε μ) (he : 0 < ε) (hp : JointRules P)
    (N : X → Ω → ℕ)
    (h : ∀ x, Succeeds P σ (fullInfo (D.task x)) (N x)
      (fun z ↦ distance B.params z (D.center x)) (ε*distance B.params 0 (D.center x))) :
    ∃ x, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N x ω : ℝ≥0∞) ∂σ := by
  by_contra! hlow
  have hu : (μ.prod σ).real (D.badUntil P) ≤ 19/20+1/32 := by
    apply Stopping.product_upper (D.event hp) (by norm_num)
    intro x
    let A := {ω | 11/10 * (ε*distance B.params 0 (D.center x)) <
      distance B.params ((P ω).out ((P ω).logbook (fullInfo (D.task x)) (N x ω))) (D.center x)}
    let C := {ω | T < N x ω}
    have h1 : σ.real A ≤ 19/20 :=
      le_of_not_gt fun h' ↦ Stopping.violates_all (mul_pos he (D.positive x))
        (h x).2.1 h' (h x).2.2.2
    have h2 : σ.real C ≤ 1/32 :=
      Stopping.overrun (measurableSet_lt measurable_const (h x).1) (hlow x)
    refine le_trans ?_ ((measureReal_union_le A C).trans (add_le_add h1 h2))
    apply ENNReal.toReal_mono (measure_ne_top σ _)
    apply measure_mono_ae
    filter_upwards [(h x).2.2.1] with ω hw
    intro hz
    rcases le_or_gt (N x ω) T with ht|ht
    · exact Or.inl (hz _ ht hw)
    · exact Or.inr ht
  linarith only [hu,D.high (σ:=σ) hp]
end Sample
end Saddle.Hard
