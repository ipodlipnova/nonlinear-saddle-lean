import Saddle.Completion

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

def oneShot (z : Pt d) (f : Pt d → Pt d) : Rules d :=
  ⟨fun _ ↦ z,fun l ↦ !l.isEmpty,fun l ↦ match l with
    | [] => 0
    | r::_ => f r.2.2⟩

theorem oneShot_joint {f : Pt d → Pt d} (z : Pt d) (hf : Measurable f) :
    JointRules (fun _ : Unit ↦ oneShot z f) := by
  intro X _ s l _ hl
  cases hl with
  | empty => exact ⟨measurable_const,measurable_const,measurable_const⟩
  | cons ha _ => exact ⟨measurable_const,measurable_const,hf.comp ha.snd.snd⟩

theorem HistoryLaw.discrete_mass {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (D : HistoryLaw d T (tight B) ε μ)
    (ht : 1 ≤ T) (he : 0 < ε) {S : Set X} (hm : MeasurableSet S)
    (hc : (D.task '' S).Countable) : μ.real S ≤ 1/100 := by
  let I := ↥(D.task '' S)
  let _ : Countable I := hc.to_subtype
  let W := fun i : I ↦ i.val
  choose R hR using fun i : I ↦ (W i).saddle_exists.exists
  obtain ⟨z,f,hf,hs⟩ := one_query W R (fun i ↦ saddle_strict (hR i))
  have hl := D.bad (oneShot z f) (oneShot_joint z hf)
  have hu : 99/100 ≤ μ.real Sᶜ := by
    refine hl.trans (measureReal_mono ?_)
    intro x hx hx'
    let i : I := ⟨D.task x, x,hx',rfl⟩
    have hh : f ((D.task x).reply z) = D.center x :=
      (hs i).trans ((D.task x).saddle_exists.unique (hR i) (D.saddle x))
    have hn : (oneShot z f).first (fullInfo (D.task x)) 1 := by
      refine ⟨rfl,?_⟩
      intro j hj
      rw [show j = 0 by omega];rfl
    have ho : (oneShot z f).predict T
        ((oneShot z f).logbook (fullInfo (D.task x)) T) = D.center x :=
      (Rules.predict_eq _ _ hn ht).trans hh
    simp only [Set.mem_ofPred_eq,ho] at hx
    have hz : distance (tight B).params (D.center x) (D.center x) = 0 := by
      simp [distance]
    linarith only [hx,hz,mul_pos he (D.positive x)]
  rw [measureReal_compl hm,probReal_univ] at hu
  linarith
end Sample
end Saddle.Hard
