import Saddle.FrameTail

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

namespace Frame
variable {n K : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] {q : ℝ} {e : V n}

/-- A geometric sufficient condition with no target probability or complexity in
its fields. A row is one vector position. The column of actual directions spans
the canonical output vectors in the tail. -/
structure SystemData (B : Shape) (d n m T : ℕ) (μ : Measure X) (q : ℝ) where
  task : X → Full (V d) (V d) (tight B)
  center : X → Pt d
  saddle : ∀ x, SaddleAt (task x).F (center x)
  smooth : ∀ x, SmoothPayoff (task x).F
  obs : Measurable (fun z : X × Pt d ↦ fullInfo (task z.1) z.2)
  point : Measurable center
  e : V n
  unit : ‖e‖ = 1
  left : X → Pt d → ℕ → V n
  right : X → Pt d → ℕ → V n
  zeroL : ∀ x, left x 0 = 0
  zeroR : ∀ x, right x 0 = 0
  metric : ∀ x z, distance (tight B).params z (center x) ^ 2 =
      gapPair e q (left x z) (right x z) m
  expose : ∀ p : Rules d, JointRules (fun _ : Unit ↦ p) →
    ∃ (K k : ℕ) (v : X → Fin K → V n), 0 < k ∧ 10000*K ≤ k ∧ Copies μ k e v ∧
      ∀ x, let z := p.predict T (p.logbook (fullInfo (task x)) T)
           visible (v x) (left x z) m T ∧ visible (v x) (right x z) m T

theorem SystemData.law (D : SystemData B d n m T μ q)
    (hq : 0 < q) (hl : q < 1) (he : 0 < ε) (hh : ε ≤ 1/2)
    (hm : m = Quadratic.chainLength q ε) (ht : T = Quadratic.budget q ε) :
    Nonempty (HistoryLaw d T (tight B) ε μ) := by
  have hr (x : X) : distance (tight B).params 0 (D.center x)^2 = gapPair D.e q 0 0 m := by
    rw [D.metric,D.zeroL,D.zeroR]
  refine ⟨⟨D.task,D.center,D.saddle,D.smooth,?_,D.obs,D.point,?_⟩⟩
  · intro x
    have hh' := hr x
    rw [at_zero D.unit] at hh'
    have hpos : 0 < ∑ i ∈ range (m+1), (q^i)^2 :=
      sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0,by simp,by simp⟩
    have h0 : 0 ≤ distance (tight B).params 0 (D.center x) := sqrt_nonneg _
    by_contra! h
    rw [le_antisymm h h0] at hh'
    linarith
  · intro p hp
    obtain ⟨K,k,v,hk,hK,hv,hz⟩ := D.expose p hp
    have hlk := hv.small hk hK
    let A := {x | 1/100 ≤ leak (v x) D.e}
    let out := fun x ↦ p.predict T (p.logbook (fullInfo (D.task x)) T)
    let E := {x | 11/10 * (ε*distance (tight B).params 0 (D.center x)) <
        distance (tight B).params (out x) (D.center x)}
    have hs : Set.univ ⊆ A ∪ E := by
      intro x _
      apply or_iff_not_imp_left.mpr
      intro hx
      exact miss hq hl he hh hm ht D.unit (hv.frame x) (hz x).1 (hz x).2
        (lt_of_not_ge hx) (hr x) (D.metric x (out x)) (sqrt_nonneg _)
    have hu := (measureReal_mono (μ:=μ) hs).trans (measureReal_union_le A E)
    rw [probReal_univ] at hu
    change μ.real A ≤ _ at hlk
    change _ ≤ μ.real E
    linarith

def FrameInput := ∀ B : Shape, 2 ≤ zval B → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
  let q := Quadratic.bilinear (zval B)
  ∃ (d n : ℕ) (X : Type) (_ : MeasurableSpace X) (μ : Measure X),
    IsProbabilityMeasure μ ∧ Nonempty
      (SystemData B d n (Quadratic.chainLength q ε) (Quadratic.budget q ε) μ q)

theorem fixed_of_frames (hyp : FrameInput) : FixedInfo := by
  intro B hz ε he hh
  obtain ⟨d,n,X,m,μ,hμ,⟨D⟩⟩ := hyp B hz ε he hh
  obtain ⟨hq,hl,_⟩ := Quadratic.bilinear_parameters (show 0 < zval B by linarith)
  exact ⟨d,X,m,μ,hμ,D.law hq hl he hh rfl rfl⟩
end Frame
end Sample
end Saddle.Hard
