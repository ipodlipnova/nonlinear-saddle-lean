import Saddle.ExactProfile

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Design
variable (D : Design)

def size := D.r*D.N
def nodes (z : Seq) := ∑ j ∈ range (D.N+1), z (D.r*j)^2
def pieces (z : Seq) := ∑ j ∈ range D.N, mass D.r (D.E j z)
def diag (u v : ℝ) := 40000*D.M*(D.n*u/v)*D.r^2
def mix := 3 * D.C * D.n

theorem nodes_le (z : Seq) : D.nodes z ≤ mass D.size z := by
  let f := fun j : ℕ ↦ D.r*j
  have he : D.nodes z = ∑ i ∈ (range (D.N+1)).image f, z i^2 :=
    (sum_image (f := fun i ↦ z i^2)
      (show Set.InjOn f (↑(range (D.N+1))) from
        fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left D.rp he)).symm
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ ↦ sq_nonneg (z i))
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.mul_le_mul_left _
    (Nat.le_of_lt_succ (mem_range.mp hj))))

theorem pieces_le (z : Seq) : D.pieces z ≤ 17/8*mass D.size z := by
  have h (N : ℕ) : ∑ j ∈ range N, ∑ i ∈ range D.r, D.E j z i ^ 2 =
      ∑ i ∈ range (D.r*N), z i^2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]
      exact congrArg (_ + ·) (sum_congr rfl fun i hi ↦ by
        simp [E,extract,(mem_range.mp hi).ne])
  have hv : ∑ j ∈ range D.N, D.E j z D.r ^ 2 ≤ 9/8*mass D.size z := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (D.nodes_le z) (by norm_num : (0:ℝ) ≤ 9/8))
    rw [nodes,sum_range_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
      (by norm_num : (0:ℝ) ≤ 9/8))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [(D.E_end i z).2,div_pow,sq_sqrt D.ρp.le,div_le_iff₀ D.ρp]
    linarith only [mul_le_mul_of_nonneg_left (ratio_bounds D.hn).1 (sq_nonneg (z (D.r*(i+1))))]
  have hh : ∑ i ∈ range (D.r*D.N), z i^2 ≤ mass D.size z := by
    rw [mass,size,sum_range_succ]; exact le_add_of_nonneg_right (sq_nonneg _)
  unfold pieces
  simp only [mass,sum_range_succ,sum_add_distrib,h]
  simp only [mass,sum_range_succ] at hv hh
  linarith only [hv,hh]

theorem S_mass (u : ℝ) (j : ℕ) (z : Seq) :
    mass D.r (D.S u j z) = (u*D.amp j)^2 * mass D.r (D.E j z) := by
  simp [S,mass,mul_pow,mul_sum]

theorem fee_pos {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (j : ℕ) : 0 ≤ D.fee u v j :=
  div_nonneg (edge_bounds D.hn _ _).1 (mul_nonneg
    (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))

theorem fee_bound {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (j : ℕ) :
    D.fee u v j * (u * D.amp j)^2 ≤ D.n*u/v := by
  have ha := D.amp_pos j
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  have he : D.fee u v j * (u*D.amp j)^2 = D.link j*u/v := by
    unfold fee;field_simp
  rw [he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (edge_bounds D.hn _ _).2 hu'.le) hv'.le

theorem row_upper {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (x y z : Seq) (j : ℕ) :
    D.fee u v j * B2 D.M D.r (D.S u j x) (D.S v j y) (D.S u j z) ≤
      14352*D.M*(D.n*u/v)*D.r^2*mass D.r (D.E j z) := by
  have hm := zero_le_one.trans D.Mp
  apply (mul_le_mul_of_nonneg_left (block_bound D.hc D.hr _ _ _).2 (D.fee_pos hu hv j)).trans
  rw [D.S_mass]
  have he := mul_le_mul_of_nonneg_right (D.fee_bound hu hv j)
    (mul_nonneg (mul_nonneg hm (sq_nonneg (D.r:ℝ))) (mass_pos D.r (D.E j z)))
  change D.fee _ _ _ * (14352*D.M*_ * _) ≤ _
  linarith only [he]

theorem second_bounds {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : 1 ≤ D.n*u/v) (x y z : Seq) :
    mass D.size z ≤ D.d2 u v x y z ∧ D.d2 u v x y z ≤ D.diag u v*mass D.size z := by
  have hn := D.nodes_le z
  have hp := D.pieces_le z
  have h1 := sum_le_sum (s := range (D.N+1)) (fun j _ ↦
    mul_le_mul_of_nonneg_right (D.coeff_bounds hu hv j).1 (sq_nonneg (z (D.r*j))))
  have h2 := sum_le_sum (s := range (D.N+1)) (fun j _ ↦
    mul_le_mul_of_nonneg_right (D.coeff_bounds hu hv j).2 (sq_nonneg (z (D.r*j))))
  rw [← mul_sum] at h1
  rw [← mul_sum] at h2
  have hd := sum_le_sum (s := range D.N) (fun j _ ↦ diff_top D.rp (D.E j z))
  have hb := sum_le_sum (s := range D.N) (fun j _ ↦ D.row_upper hu hv x y z j)
  rw [← mul_sum] at hd hb
  have hm := zero_le_one.trans D.Mp
  have hr : (2:ℝ) ≤ D.r := by exact_mod_cast D.hr
  have hn' := zero_le_one.trans hs
  have hf := diagonal_arithmetic D.Mp hs hr
  have hh := D.hc
  unfold d2
  constructor
  · have hc : 0 ≤ ∑ j ∈ range D.N, D.fee u v j *
        B2 D.M D.r (D.S u j x) (D.S v j y) (D.S u j z) :=
      sum_nonneg fun j _ ↦ mul_nonneg (D.fee_pos hu hv j) (block_bound hh D.hr _ _ _).1
    have hg : 128 * mass D.size z ≤ 129*D.nodes z +
        ∑ j ∈ range D.N, diffEnergy D.r (D.E j z) :=
      global_coercivity D.rp _ _ _
    have hg' := sum_nonneg (s := range D.N) (fun j _ ↦ energy_pos D.r (D.E j z))
    unfold nodes at hg
    linarith only [hc,hg,hg',h1]
  · have he := mul_le_mul_of_nonneg_right hf (mass_pos D.size z)
    have h3 := mul_le_mul_of_nonneg_left hp (sq_nonneg (D.r:ℝ))
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hm hn')
    unfold nodes at hn
    unfold pieces at h3 h4
    unfold diag
    linarith only [hn,h2,hd,hb,he,h3,h4]


theorem scale_root {u : ℝ} (hu : 1 ≤ u) (j : ℕ) (z : Seq) :
    √(mass D.r (D.S u j z)) = u * D.amp j * √(mass D.r (D.E j z)) := by
  rw [D.S_mass,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq
    (mul_nonneg (zero_le_one.trans hu) (D.amp_pos j).le)]

theorem S_sub (u : ℝ) (j : ℕ) (y w : Seq) :
    D.S u j y - D.S u j w = D.S u j (y-w) := by
  ext i
  simp only [S,Pi.smul_apply,Pi.sub_apply,E,extract,smul_eq_mul]
  split <;> ring

theorem row_mixed {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (x y w z : Seq) (j : ℕ) :
    |D.fee u v j * B1 D.M D.r (D.S u j x) (D.S v j y) (D.S u j z) -
     D.fee u v j * B1 D.M D.r (D.S u j x) (D.S v j w) (D.S u j z)| ≤
     D.n*D.C*(√(mass D.r (D.E j (y-w))) * √(mass D.r (D.E j z))) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (D.fee_pos hu hv _)]
  apply (mul_le_mul_of_nonneg_left (mixed_local D.hc D.rp _ _ _ _ _) (D.fee_pos hu hv _)).trans
  rw [D.S_sub,D.scale_root hv,D.scale_root hu]
  have ha := D.amp_pos j
  have hc := zero_le_one.trans D.hc.one
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (edge_bounds D.hn D.N (j+1)).2 hc)
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
  unfold fee link
  exact le_of_eq (by field_simp)

theorem mixed {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (x y w z : Seq) :
    |D.d1 u v x y z - D.d1 u v x w z| ≤
      D.mix * (√(mass D.size (y-w)) * √(mass D.size z)) := by
  rw [d1,d1,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun j _ ↦ D.row_mixed hu hv x y w z j)).trans
  rw [← mul_sum]
  have hc := zero_le_one.trans D.hc.one
  have hn := D.np
  have hs := Real.sum_sqrt_mul_sqrt_le (range D.N) (fun j ↦ mass_pos D.r (D.E j (y-w)))
    (fun j ↦ mass_pos D.r (D.E j z))
  apply (mul_le_mul_of_nonneg_left hs (mul_nonneg hn.le hc)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (sqrt_le_sqrt (D.pieces_le (y-w)))
    (sqrt_le_sqrt (D.pieces_le z)) (sqrt_nonneg _) (sqrt_nonneg _)) (mul_nonneg hn.le hc)).trans
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 17/8),sqrt_mul (by norm_num : (0:ℝ) ≤ 17/8),
    mul_mul_mul_comm (√(17/8)), Real.mul_self_sqrt (by norm_num), mix]
  linarith only [mul_nonneg (mul_nonneg hn.le hc)
    (mul_nonneg (sqrt_nonneg (mass D.size (y-w))) (sqrt_nonneg (mass D.size z)))]

end Design
end Saddle.Hard
