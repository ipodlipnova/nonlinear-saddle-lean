import Saddle.MassBound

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

/-- A fixed-length list of jointly measurable records, newest first. -/
inductive Records {Y : Type} [MeasurableSpace Y] : (Y → History (V d)) → Prop
  | empty : Records (fun _ ↦ [])
  | cons {l : Y → History (V d)} {a : Y → Pt d × ℝ × Pt d}
      (ha : Measurable a) (hl : Records l) : Records (fun y ↦ a y :: l y)

/-- The three decision functions must preserve measurability on arbitrary
measurable parameterizations of seeds and finite transcripts. -/
def JointRules (P : Ω → Rules d) :=
  ∀ (Y : Type) [MeasurableSpace Y] (s : Y → Ω) (l : Y → History (V d)),
    Measurable s → Records l →
    Measurable (fun y ↦ (P (s y)).ask (l y)) ∧
    Measurable (fun y ↦ (P (s y)).halt (l y)) ∧ Measurable (fun y ↦ (P (s y)).out (l y))

theorem JointRules.fixed (hp : JointRules P) (ω : Ω) : JointRules (fun _ : Unit ↦ P ω) :=
  fun Y _ _ l _ hl ↦ hp Y (fun _ ↦ ω) l measurable_const hl

theorem JointRules.books (hp : JointRules P)
    (ho : Measurable (fun z : X × Pt d ↦ O z.1 z.2)) (t : ℕ) :
    Records (fun z : X × Ω ↦ (P z.2).logbook (O z.1) t) := by
  induction t with
  | zero => exact Records.empty
  | succ t ih =>
    have hq := (hp _ Prod.snd _ measurable_snd ih).1
    exact Records.cons (hq.prodMk (ho.comp (measurable_fst.prodMk hq))) ih

theorem JointRules.first (hp : JointRules P)
    (ho : Measurable (fun z : X × Pt d ↦ O z.1 z.2)) (t : ℕ) :
    MeasurableSet {z : X × Ω | (P z.2).first (O z.1) t} := by
  have hh (n : ℕ) := (hp _ Prod.snd _ measurable_snd (hp.books ho n)).2.1
  unfold Rules.first
  rw [Set.ofPred_and]
  refine (measurableSet_eq_fun (hh t) measurable_const).inter ?_
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter
    (fun _ ↦ measurableSet_eq_fun (hh i) measurable_const))

theorem Records.recode {l : Y → History (V d)} (hl : Records l)
    {f : Pt d → ℝ × Pt d → ℝ × Pt d}
    (hf : Measurable (fun z : Pt d × ℝ × Pt d ↦ f z.1 z.2)) :
    Records (fun y ↦ (l y).map fun x ↦ (x.1,f x.1 x.2)) := by
  induction hl with
  | empty => exact Records.empty
  | cons ha _ ih => exact Records.cons (ha.fst.prodMk (hf.comp ha)) ih

theorem JointRules.change (hp : JointRules P)
    {f : Pt d → ℝ × Pt d → ℝ × Pt d}
    (hf : Measurable (fun z : Pt d × ℝ × Pt d ↦ f z.1 z.2)) :
    JointRules (fun ω ↦ (P ω).change f) :=
  fun Y _ s _ hs hl ↦ hp Y s _ hs (hl.recode hf)

theorem JointRules.strip (hp : JointRules P) (A : Params) :
    JointRules (fun ω ↦ (P ω).change (stripInfo A)) := by
  apply hp.change
  have hh : Continuous (fun z : Pt d × ℝ × Pt d ↦ stripInfo A z.1 z.2) := by
    unfold stripInfo Plan.strip quad pair
    fun_prop
  exact hh.measurable
end Sample
end Saddle.Hard
