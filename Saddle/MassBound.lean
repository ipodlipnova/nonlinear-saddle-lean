import Saddle.CountableLaw

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Set
variable {B : Shape} {w v : Full (V d) (V d) (tight B)}

local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

theorem saddle_strict {w : Full (V d) (V d) B} {r : Pt d} (hr : SaddleAt w.F r) :
    StrictAt B.params w.F r := by
  obtain ⟨u,hu⟩ := (Full.link B).root (Term.zero (Full.oracle B) (V d))
    (Term.zero (Full.oracle B) (V d)) w
  have hh := w.strict u hu
  rw [hh.unique.2 r hr];exact hh

def lookup (z : Pt d) (f : Pt d → Pt d) : Tree (V d) :=
  Plan.ask 2 z (fun y ↦ .done (f y))

theorem lookup_borel {f : Pt d → Pt d} (z : Pt d) (hf : Measurable f) :
    BorelRules (fun _ : Unit ↦ lookup z f) := by
  have he (v : ℕ → Pt d) (n : ℕ) :
      after (lookup z f) (n+1) v = Plan.done (f (v 0)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step (v (n+1)) (after _ (n+1) v) = _
      rw [ih];rfl
  rintro (_|n)
  · exact ⟨measurable_const,measurable_const,measurable_const⟩
  simp only [he,nextQuery,result,halted]
  exact ⟨measurable_const,hf.comp ((measurable_pi_apply 0).comp measurable_snd),measurable_const⟩

theorem HardLaw.discrete_mass {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (D : HardLaw d T (tight B) ε μ)
    (ht : 1 ≤ T) (he : 0 < ε) {S : Set X} (hm : MeasurableSet S)
    (hc : (D.task '' S).Countable) : μ.real S ≤ 1/100 := by
  let I := ↥(D.task '' S)
  let _ : Countable I := hc.to_subtype
  let W := fun i : I ↦ i.val
  choose R hR using fun i : I ↦ (W i).saddle_exists.exists
  obtain ⟨z,f,hf,hs⟩ := one_query W R (fun i ↦ saddle_strict (hR i))
  have hl := D.fail (lookup z f) (lookup_borel z hf)
  have hu : 99/100 ≤ μ.real Sᶜ := by
    refine hl.trans (measureReal_mono ?_)
    intro x hx hx'
    let i : I := ⟨D.task x, x,hx',rfl⟩
    have hh : f ((D.task x).reply z) = D.center x :=
      (hs i).trans ((D.task x).saddle_exists.unique (hR i) (D.saddle x))
    have hb : (lookup z f).total (D.task x).reply ≤ T := ht
    have ho : result (remaining (lookup z f) (D.task x) T) = D.center x :=
      (saved _ _ hb).trans hh
    simp only [Set.mem_ofPred_eq,capErr,ho] at hx
    have hz : distance (tight B).params (D.center x) (D.center x) = 0 := by
      simp [distance]
    linarith only [hx,hz,mul_pos he (D.positive x)]
  rw [measureReal_compl hm,probReal_univ] at hu
  linarith
end Sample
end Saddle.Hard
