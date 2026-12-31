import Saddle.Domination

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

def mass (r : ℕ) (h : Seq) := ∑ i ∈ range (r+1), h i ^ 2
theorem mass_pos (r : ℕ) (h : Seq) : 0 ≤ mass r h := sum_nonneg fun _ _ ↦ sq_nonneg _
theorem ends {r : ℕ} (hr : 0 < r) (h : Seq) : h 0^2 + h r^2 ≤ mass r h := by
  rw [mass, sum_range_succ]
  exact add_le_add_left (single_le_sum (f := fun i ↦ h i ^ 2) (fun _ _ ↦ sq_nonneg _)
    (mem_range.mpr hr)) _

theorem diff_top {r : ℕ} (hr : 0 < r) (h : Seq) :
    diffEnergy r h ≤ 1024*(r:ℝ)^2*mass r h := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hb (i : ℕ) : scaled r h i ^2 ≤ 256 * r * h i ^2 := by
    unfold scaled
    split
    · nlinarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg (h i)),sq_nonneg (h i)]
    · rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      exact le_of_eq (by ring)
  have he (i : ℕ) : diff r h i ^2 ≤ 512 * (r:ℝ)^2 * (h i^2 + h (i+1)^2) := by
    rw [diff,mul_pow,sq_sqrt (by positivity)]
    have hi : (scaled r h i-scaled r h (i+1))^2 ≤ 512*r*(h i^2+h (i+1)^2) := by
      linarith only [hb i,hb (i+1),sq_nonneg (scaled r h i+scaled r h (i+1))]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)
  apply (sum_le_sum (s := range r) (fun i _ ↦ he i)).trans
  rw [← mul_sum,sum_add_distrib]
  have h0 : ∑ i ∈ range r, h i ^ 2 ≤ mass r h := by
    rw [mass,sum_range_succ]; exact le_add_of_nonneg_right (sq_nonneg _)
  have h1 : ∑ i ∈ range r, h (i+1)^2 ≤ mass r h := by
    rw [mass,sum_range_succ']; exact le_add_of_nonneg_right (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h0 h1) (sq_nonneg (r:ℝ))]

theorem U_top {r : ℕ} (hr : 2 ≤ r) (x h : Seq) :
    U2 r x h ≤ 7176*(r:ℝ)^2*mass r h := by
  have hp : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  linarith only [curvature_top r x h, diff_top (by omega : 0 < r) h, ends (by omega : 0 < r) h,
    mul_le_mul_of_nonneg_right (one_le_pow₀ hp (n:=2)) (mass_pos r h),sq_nonneg (h r)]

def block (M : ℝ) (r : ℕ) (x y : Seq) :=
  M*(U r x-U r y) + Phi (endpoint r x y)
def B1 (M : ℝ) (r : ℕ) (x y h : Seq) :=
  M*U1 r x h + phi1 (endpoint r x y) (dir r h)
def B2 (M : ℝ) (r : ℕ) (x y h : Seq) :=
  M*U2 r x h + phi2 (endpoint r x y) (dir r h)

theorem block_skew (M : ℝ) (r : ℕ) (x y : Seq) : block M r x y = -block M r y x := by
  simp only [block,Phi,endpoint]
  rw [coupling_skew]; ring

theorem block_jet (M : ℝ) (r : ℕ) (x y h : Seq) :
    Jet (fun t ↦ block M r (line x h t) y) (B1 M r x y h) (B2 M r x y h) := by
  have hb := (((U_jet r x h).sub (Jet.const (U r y))).scale M).add
    (phi_jet (x 0) (y 0) (x r) (y r) (h 0) (h r))
  simpa only [sub_zero] using! hb

theorem block_bound {C : ℝ} (hc : Bounds C) {r : ℕ} (hr : 2 ≤ r) (x y h : Seq) :
    0 ≤ B2 (100*C) r x y h ∧ B2 (100*C) r x y h ≤ 14352*(100*C)*r^2*mass r h := by
  have he := curvature_arithmetic rfl (domination hc (by omega : 0 < r) x y h)
  exact ⟨he.1,he.2.trans ((mul_le_mul_of_nonneg_left (U_top hr x h)
    (show 0 ≤ 2*(100*C) by linarith [hc.one])).trans_eq (by ring))⟩

theorem phi1_cross (z w d : Quad) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ phi1 (z+s • w) d)
      (iteratedFDeriv ℝ 2 Phi (z+t • w) ![w,d]) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ z+s • w) w t := by
    simpa using ((hasDerivAt_id' t).smul_const w).const_add z
  have hs : ContDiff ℝ (2 : ℕ) Phi := coupling_smooth 2
  have he := ((hs.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hd
  simpa [phi1,iteratedFDeriv_two_apply,Function.comp_def] using
    he.clm_apply (hasDerivAt_const t d)

theorem mixed_local {C : ℝ} (hc : Bounds C) {r : ℕ} (hr : 0 < r) (M : ℝ)
    (x y v h : Seq) : |B1 M r x y h - B1 M r x v h| ≤
      C * (√(mass r (y-v)) * √(mass r h)) := by
  let z := endpoint r x v
  let w : Quad := (0,y 0-v 0,0,y r-v r)
  have he : z+w = endpoint r x y := by ext <;> simp [z,w,endpoint]
  have hh := phi1_cross z w (dir r h)
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t ↦ (hh t).continuousAt) |>.continuousOn)
    (fun t _ ↦ hh t)
  simp only [one_smul,he,zero_smul,add_zero,sub_zero,div_one] at ht
  rw [B1,B1,add_sub_add_left_eq_sub,← show _ = phi1 (endpoint r x y) (dir r h) -
    phi1 (endpoint r x v) (dir r h) from ht]
  apply (hc.phi _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hc.one)
  apply mul_le_mul _ _ (sqrt_nonneg _) (sqrt_nonneg _)
  · apply sqrt_le_sqrt; simpa [len4,w] using ends hr (y-v)
  · apply sqrt_le_sqrt; simpa [len4,dir] using ends hr h

end Saddle.Hard
