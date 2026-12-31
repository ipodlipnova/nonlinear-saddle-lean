import Saddle.Endpoint

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

/-! The exact potential U of a length-r block. We only access entries up to r. -/
abbrev Seq := ℕ → ℝ
def line (x h : Seq) (t : ℝ) : Seq := fun i ↦ x i + t*h i
def dotD (r : ℕ) (x h : Seq) := ∑ i ∈ range r, diff r x i * diff r h i
def radius (r : ℕ) (x : Seq) := √(1+x 0^2+diffEnergy r x)
def gap (r : ℕ) (x : Seq) := radius r x - x 0
def rad1 (r : ℕ) (x h : Seq) := (x 0*h 0 + dotD r x h)/radius r x
def rad2 (r : ℕ) (x h : Seq) := (h 0^2 + diffEnergy r h - rad1 r x h^2)/radius r x
def gap1 (r : ℕ) (x h : Seq) := rad1 r x h - h 0
def U (r : ℕ) (x : Seq) :=
  1/2*diffEnergy r x + 1/2*gap r x^2 + x 0 + pen (x 0) + pen (x r)
def U1 (r : ℕ) (x h : Seq) :=
  dotD r x h + gap r x * gap1 r x h + h 0 + slope (x 0)*h 0 + slope (x r)*h r
def U2 (r : ℕ) (x h : Seq) :=
  diffEnergy r h + gap1 r x h^2 + gap r x*rad2 r x h +
    bump (x 0)*h 0^2 + bump (x r)*h r^2

theorem diff_line (r : ℕ) (x h : Seq) (t : ℝ) (i : ℕ) :
    diff r (line x h t) i = diff r x i + t * diff r h i := by
  simp only [diff,scaled,line]
  split_ifs <;> ring

theorem energy_pos (r : ℕ) (x : Seq) : 0 ≤ diffEnergy r x :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem rad_pos (r : ℕ) (x : Seq) : 0 < radius r x :=
  sqrt_pos_of_pos (by linarith [sq_nonneg (x 0),energy_pos r x])

theorem rad_sq (r : ℕ) (x : Seq) : radius r x ^ 2 = 1+x 0^2+diffEnergy r x :=
  sq_sqrt (by linarith [sq_nonneg (x 0),energy_pos r x])

theorem diff_jet (r : ℕ) (x h : Seq) :
    Jet (fun t ↦ diffEnergy r (line x h t)) (2*dotD r x h) (2*diffEnergy r h) := by
  have H (i : ℕ) : Jet (fun t ↦ diff r (line x h t) i ^ 2)
      (2*(diff r x i * diff r h i)) (2*diff r h i ^ 2) := by
    simp only [diff_line]
    simpa [mul_assoc] using (Jet.affine (diff r x i) (diff r h i)).sqr
  unfold dotD diffEnergy
  rw [mul_sum,mul_sum]
  exact Jet.sum (F := fun i t ↦ diff r (line x h t) i ^ 2) (fun i _ ↦ H i)

theorem radius_jet (r : ℕ) (x h : Seq) :
    Jet (fun t ↦ radius r (line x h t)) (rad1 r x h) (rad2 r x h) := by
  have hs : Jet (fun t ↦ 1 + (line x h t) 0 ^ 2 + diffEnergy r (line x h t))
      (2*(x 0*h 0 + dotD r x h)) (2*(h 0^2 + diffEnergy r h)) := by
    have hu := ((Jet.const 1).add (Jet.affine (x 0) (h 0)).sqr).add (diff_jet r x h)
    simp only [zero_mul,add_zero,mul_zero,zero_add] at hu
    convert! hu using 1 <;> ring
  have he := hs.root fun t ↦ by linarith [sq_nonneg (line x h t 0),energy_pos r (line x h t)]
  rw [show line x h 0 = x by ext; simp [line]] at he
  unfold rad2 rad1 radius
  rw [show 2*(x 0*h 0 + dotD r x h)/(2*√(1+x 0^2+diffEnergy r x)) =
    (x 0*h 0 + dotD r x h)/√(1+x 0^2+diffEnergy r x) by rw [mul_div_mul_left _ _ two_ne_zero],
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  exact he

theorem U_jet (r : ℕ) (x h : Seq) :
    Jet (fun t ↦ U r (line x h t)) (U1 r x h) (U2 r x h) := by
  have hg : Jet (fun t ↦ gap r (line x h t)) (gap1 r x h) (rad2 r x h) := by
    simpa only [sub_zero] using! (radius_jet r x h).sub (Jet.affine (x 0) (h 0))
  have hu := (((((diff_jet r x h).scale (1/2)).add (hg.sqr.scale (1/2))).add
    (Jet.affine (x 0) (h 0))).add (pen_jet (x 0) (h 0))).add (pen_jet (x r) (h r))
  rw [show line x h 0 = x by ext; simp [line]] at hu
  unfold U1 U2
  convert! hu using 1 <;> ring

theorem dot_bound (r : ℕ) (x h : Seq) :
    (dotD r x h)^2 ≤ diffEnergy r x * diffEnergy r h :=
  sum_mul_sq_le_sq_mul_sq _ _ _

theorem rad1_bound (r : ℕ) (x h : Seq) :
    rad1 r x h ^2 ≤ h 0^2 + diffEnergy r h := by
  rw [rad1,div_pow,div_le_iff₀ (pow_pos (rad_pos _ _) _), rad_sq]
  have h1 := dot_bound r x h
  have h2 : 2 * (x 0 * dotD r x h) * h 0 ≤
      x 0^2 * diffEnergy r h + h 0^2 * diffEnergy r x := by
    have hs : (2 * (x 0 * dotD r x h) * h 0)^2 ≤
        (x 0^2 * diffEnergy r h + h 0^2 * diffEnergy r x)^2 := by
      linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (2*x 0*h 0)),
        sq_nonneg (x 0^2 * diffEnergy r h - h 0^2 * diffEnergy r x)]
    exact le_of_sq_le_sq hs (add_nonneg (mul_nonneg (sq_nonneg _) (energy_pos _ _))
      (mul_nonneg (sq_nonneg _) (energy_pos _ _)))
  linarith only [h1,h2,energy_pos r h,sq_nonneg (h 0)]

theorem gap_bounds (r : ℕ) (x : Seq) : 0 ≤ gap r x ∧ gap r x ≤ 2*radius r x := by
  have he : |x 0| ≤ radius r x := by
    apply le_of_sq_le_sq _ (rad_pos _ _).le
    rw [sq_abs,rad_sq]; linarith [energy_pos r x]
  rw [abs_le] at he
  unfold gap; constructor <;> linarith

theorem curvature_floor (r : ℕ) (x h : Seq) :
    diffEnergy r h + gap1 r x h^2 + bump (x 0)*h 0^2 + bump (x r)*h r^2 ≤ U2 r x h := by
  have hr : 0 ≤ rad2 r x h := div_nonneg (sub_nonneg.mpr (rad1_bound _ _ _)) (rad_pos _ _).le
  unfold U2
  linarith only [mul_nonneg (gap_bounds r x).1 hr]

theorem curvature_top (r : ℕ) (x h : Seq) :
    U2 r x h ≤ 7 * (h 0^2+diffEnergy r h) + (h 0^2 + h r^2) := by
  have hb := rad1_bound r x h
  have hv : gap r x * rad2 r x h ≤ 2*(h 0^2+diffEnergy r h) := by
    rw [rad2,← mul_div_assoc,div_le_iff₀ (rad_pos _ _)]
    linarith only [mul_le_mul_of_nonneg_right (gap_bounds r x).2 (sub_nonneg.mpr hb),
      mul_nonneg (rad_pos r x).le (sq_nonneg (rad1 r x h))]
  unfold U2 gap1
  linarith only [hv,hb,sq_nonneg (rad1 r x h+h 0),sq_nonneg (h 0),energy_pos r h,
    mul_le_mul_of_nonneg_right (bump_range (x 0)).2 (sq_nonneg (h 0)),
    mul_le_mul_of_nonneg_right (bump_range (x r)).2 (sq_nonneg (h r))]

end Saddle.Hard
