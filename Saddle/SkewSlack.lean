import Saddle.RescaleLaw

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H s : ℝ} {J : Pt d → ℝ}

open Saddle.Quadratic Saddle.Hard.Quad

theorem skew_ok (hc : 0 < c) (m : ℕ) :
    let q := bilinear c
    let W := skew q m
    Good 1 1 c (Q W W) (gradQ W) (gradQ W) := by
  intro q W
  obtain ⟨hq,hu,hc',_⟩ := bilinear_parameters hc
  have hj (i) : |W.j i| ≤ q/(1-q^2) := by
    obtain ⟨hn,hb,_⟩ := edge_bounds hq hu m i
    exact (abs_of_nonneg hn).le.trans hb
  have hd (i) : 0 ≤ W.d i ∧ W.d i ≤ 0 := ⟨le_rfl,le_rfl⟩
  simpa only [mul_zero,add_zero,← mul_div_assoc,q,hc'] using Quad.good rfl hd hd hj

theorem skew_flat (hc : 0 < c) (m : ℕ) :
    let W := skew (bilinear c) m
    Flat (residual (Q W W)) := by
  intro W
  apply flat_of_support (skew_ok hc m)
  intro k x y hx hy
  let q := bilinear c
  change Supported (coordPrefix (m+1) (k+1)) (op (gradQ (skew q m)) (gradQ (skew q m)) (pair x y))
  rw [skew_eq]
  have h {x : V (m+1)} (hs : x ∈ coordPrefix (m+1) k) (i : ℕ) (hi : k ≤ i) :
      entry x i = 0 := by
    unfold entry;split
    · exact hs _ hi
    · rfl
  have hh {x y : V (m+1)} (h1 : x ∈ coordPrefix (m+1) k)
      (h2 : y ∈ coordPrefix (m+1) k) (i : Fin (m+1)) (hi : k+1 ≤ i.val) :
      skewRow q m x y i.val = 0 := by
    cases hs : i.val with
    | zero => omega
    | succ j =>
      rw [skewRow,h h1 (j+1) (by omega),h h2 j (by omega),h h2 (j+2) (by omega)];ring
  exact ⟨hh hx hy,hh hy hx⟩

theorem skew_mass (q : ℝ) (m k : ℕ) :
    mass k (profile q 1 m) = 2*∑ i ∈ Ico k (m+1), (q^i)^2 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [col,dif_pos (mem_Ico.mp hi).2]
  change (q^i)^2+(1*q^i)^2 = _
  ring

end Sample
end Saddle.Hard
