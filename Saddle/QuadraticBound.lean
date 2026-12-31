import Saddle.QuadraticForm

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Quad
open Saddle.Quadratic Saddle.Oracle Saddle.Resisting
variable {m : ℕ}


theorem energy (x : X m) : ∑ i ∈ range (m+1), entry x i ^2 = ‖x‖^2 := by
  simp only [sq,← product,real_inner_self_eq_norm_sq]

theorem trunc (x : X m) :
    (∑ i ∈ range m, entry x i ^2) ≤ ‖x‖^2 ∧
    (∑ i ∈ range m, entry x (i+1) ^2) ≤ ‖x‖^2 := by
  rw [← energy]
  constructor
  · rw [sum_range_succ];exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [sum_range_succ'];exact le_add_of_nonneg_right (sq_nonneg _)

theorem loss {W : Coeff m} {D : ℝ} (hd : ∀ i, 0 ≤ W.d i ∧ W.d i ≤ D) (x : X m) :
    1*‖x‖^2 ≤ curv W x ∧ curv W x ≤ (1+4*D)*‖x‖^2 := by
  have hp := (hd 0).1.trans (hd 0).2
  rw [one_mul,curv]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ mul_nonneg (hd i).1 (sq_nonneg _))
  have hi : ∑ i ∈ range m, W.d i * dd x i ^2 ≤
      ∑ i ∈ range m, (2*D)*(entry x i^2 + entry x (i+1)^2) := by
    refine sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right (hd i).2 (sq_nonneg _)).trans ?_
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by unfold dd; nlinarith [sq_nonneg (entry x i+entry x (i+1))]) hp
  rw [← mul_sum,sum_add_distrib] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left (add_le_add (trunc x).1 (trunc x).2) hp]

theorem adjacent (x y : X m) :
    (∑ i ∈ range m, |entry x i| * |entry y (i+1)|) ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have hc := sum_mul_sq_le_sq_mul_sq (range m) (fun i ↦ |entry x i|) (fun i ↦ |entry y (i+1)|)
  simp only [sq_abs] at hc
  rw [mul_pow]
  exact hc.trans (mul_le_mul (trunc x).1 (trunc y).2 (by positivity) (sq_nonneg _))

theorem cross_bound {W : Coeff m} {B : ℝ} (hj : ∀ i, |W.j i| ≤ B) (x y : X m) :
    |cross W x y| ≤ 2*B*‖y‖*‖x‖ := by
  have hp := (abs_nonneg _).trans (hj 0)
  have ht : |cross W x y| ≤ ∑ i ∈ range m, B*(|entry x i| * |entry y (i+1)| +
      |entry y i| * |entry x (i+1)|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul (hj i) ?_ (abs_nonneg _) hp
    simpa only [abs_mul,mul_comm |entry x (i+1)|] using
      abs_sub (entry x i * entry y (i+1)) (entry x (i+1)*entry y i)
  rw [← mul_sum,sum_add_distrib] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (add_le_add (adjacent x y) (adjacent y x)) hp]

theorem lipschitz {W : Coeff m} {B : ℝ} (hj : ∀ i, |W.j i| ≤ B) (x y v : X m) :
    ‖gradQ W x y - gradQ W x v‖ ≤ 2*B*‖y-v‖ := by
  let z := gradQ W x y - gradQ W x v
  have hz : ⟪z,z⟫ = cross W z (y-v) := by
    change ⟪gradQ W x y - gradQ W x v,z⟫ = _
    rw [inner_sub_left,pairing,pairing,add_sub_add_left_eq_sub,cross,cross,cross,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [ent_sub];ring
  have he := cross_bound hj z (y-v)
  rw [← hz,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq] at he
  rcases (norm_nonneg z).eq_or_lt with h|h
  · have := (abs_nonneg _).trans (hj 0)
    exact h.ge.trans (by positivity)
  · exact le_of_mul_le_mul_right he h

end Quad
end Saddle.Hard
