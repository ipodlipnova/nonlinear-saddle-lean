import Saddle.FrameAverage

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

def energyPair (u w : ℕ → V n) (I : Finset ℕ) :=
  ∑ i ∈ I, (‖u i‖^2+‖w i‖^2)

def gapPair (e : V n) (q : ℝ) (u w : ℕ → V n) (m : ℕ) :=
  energyPair (fun i ↦ u i - (q^i) • e) (fun i ↦ w i - (q^i) • e) (range (m+1))

theorem at_zero (he : ‖e‖ = 1) :
    gapPair e q 0 0 m = 2*∑ i ∈ range (m+1), (q^i)^2 := by
  simp only [gapPair,energyPair,Pi.zero_apply,zero_sub,norm_neg,norm_smul,he,Real.norm_eq_abs,
    mul_one,sq_abs,← two_mul,← mul_sum]

theorem projected {v : Fin K → V n} {u w : ℕ → V n} (he : ‖e‖ = 1)
    (hv : Orthonormal ℝ v) (hu : visible v u m T) (hw : visible v w m T) :
    2*((1-leak v e)*(∑ i ∈ Ico (2*T) (m+1), (q^i)^2)) ≤ gapPair e q u w m := by
  rw [two_mul]
  apply (add_le_add (tail he hv hu) (tail he hv hw)).trans
  unfold layers gapPair energyPair
  rw [← sum_add_distrib]
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2) (fun i _ _ ↦ by positivity)

theorem miss {v : Fin K → V n} {u w : ℕ → V n} {r b : ℝ}
    (hq : 0 < q) (hl : q < 1) (he : 0 < ε) (hh : ε ≤ 1/2)
    (hm : m = Quadratic.chainLength q ε) (ht : T = Quadratic.budget q ε)
    (hunit : ‖e‖ = 1) (hv : Orthonormal ℝ v) (hu : visible v u m T) (hw : visible v w m T)
    (hc : leak v e < 1/100) (hr : r^2 = gapPair e q 0 0 m)
    (hb : b^2 = gapPair e q u w m) (hn : 0 ≤ b) :
    11/10 * (ε*r) < b := by
  have ht' : 2*ε^2*(∑ i ∈ range (m+1), (q^i)^2) <
      ∑ i ∈ Ico (2*T) (m+1), (q^i)^2 := by
    rw [hm,ht];exact (Quadratic.hidden_tail hq hl he hh).2.2
  rw [at_zero hunit] at hr
  have hh' := (projected (q:=q) hunit hv hu hw).trans_eq hb.symm
  have hs : 0 ≤ ∑ i ∈ Ico (2*T) (m+1), (q^i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx : (11/10*(ε*r))^2 < b^2 := by
    linarith only [ht',hh',mul_le_mul_of_nonneg_right hc.le hs,
      congrArg (ε^2*·) hr,sq_nonneg (ε*r)]
  exact (le_abs_self _).trans_lt ((sq_lt_sq.mp hx).trans_eq (abs_of_nonneg hn))

end Frame
end Sample
end Saddle.Hard
