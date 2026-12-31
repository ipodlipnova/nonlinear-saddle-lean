import Saddle.Jets

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

def bump (t : ℝ) := 1 - smoothTransition (t-4) - smoothTransition (-t-4)
def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t
def slope := primitive bump
def pen := primitive slope

theorem bump_eq (t : ℝ) : bump t = 1 - smoothTransition (|t|-4) := by
  unfold bump
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,smoothTransition.zero_of_nonpos (by linarith : -t-4 ≤ 0),sub_zero]
  · rw [abs_of_nonpos h,smoothTransition.zero_of_nonpos (by linarith : t-4 ≤ 0),sub_zero]

theorem bump_range (t : ℝ) : 0 ≤ bump t ∧ bump t ≤ 1 := by
  rw [bump_eq]
  exact ⟨sub_nonneg.mpr (smoothTransition.le_one _),sub_le_self _ (smoothTransition.nonneg _)⟩

theorem bump_one {t : ℝ} (h : t^2 ≤ 16) : bump t = 1 := by
  have he : |t| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith
  rw [bump_eq, smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem bump_smooth (n : ℕ) : ContDiff ℝ n bump := by
  have h : ContDiff ℝ n smoothTransition := smoothTransition.contDiff
  exact (contDiff_const.sub (h.comp (contDiff_id.sub contDiff_const))).sub
    (h.comp (contDiff_id.neg.sub contDiff_const))

theorem primitive_D {f : ℝ → ℝ} (h : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem primitive_smooth {f : ℝ → ℝ} (h : ∀ n : ℕ, ContDiff ℝ n f) (n : ℕ) :
    ContDiff ℝ n (primitive f) := by
  have hd : Differentiable ℝ (primitive f) :=
    fun x ↦ (primitive_D (h 0).continuous x).differentiableAt
  cases n with
  | zero => simpa using hd.continuous
  | succ n =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨hd,by simp,?_⟩
    rw [show deriv (primitive f) = f from funext fun x ↦ (primitive_D (h 0).continuous x).deriv]
    exact h n

theorem slope_smooth (n : ℕ) : ContDiff ℝ n slope := primitive_smooth bump_smooth n
theorem pen_smooth (n : ℕ) : ContDiff ℝ n pen := primitive_smooth slope_smooth n
theorem slope_D (x : ℝ) : HasDerivAt slope (bump x) x :=
  primitive_D (bump_smooth 0).continuous x
theorem pen_D (x : ℝ) : HasDerivAt pen (slope x) x :=
  primitive_D (slope_smooth 0).continuous x

@[simp] theorem slope_zero : slope 0 = 0 := by simp [slope, primitive]

theorem slope_bound {x : ℝ} (hx : 4 ≤ x) : 0 ≤ slope x ∧ slope x ≤ 5 := by
  have h (y : ℝ) (hy : 4 ≤ y) : 0 ≤ slope y ∧ slope y ≤ y := by
    obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope slope bump (by linarith : 0 < y)
      (slope_smooth 0).continuous.continuousOn (fun t _ ↦ slope_D t)
    rw [slope_zero,sub_zero,sub_zero,eq_div_iff (by linarith : y ≠ 0)] at he
    rw [← he]
    exact ⟨mul_nonneg (bump_range _).1 (by linarith),
      mul_le_of_le_one_left (by linarith) (bump_range _).2⟩
  rcases le_or_gt x 5 with hu|hu
  · exact ⟨(h x hx).1, (h x hx).2.trans hu⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope slope bump hu
    (slope_smooth 0).continuous.continuousOn (fun t _ ↦ slope_D t)
  rw [bump_eq, abs_of_pos (by linarith [ht.1] : 0 < t),
    smoothTransition.one_of_one_le (by linarith [ht.1]), sub_self,
    eq_div_iff (sub_ne_zero.mpr hu.ne'),zero_mul] at he
  rw [show slope x = slope 5 by linarith]
  exact h 5 (by norm_num)

theorem pen_jet (x u : ℝ) :
    Jet (fun t ↦ pen (x+t*u)) (slope x*u) (bump x*u^2) := by
  have ha (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x+s*u) u t := by
    simpa using ((hasDerivAt_id' t).mul_const u).const_add x
  have hd (t : ℝ) := (pen_D _).comp t (ha t)
  refine ⟨fun t ↦ (hd t).differentiableAt,by simpa [Function.comp_def] using hd 0,?_⟩
  rw [show deriv (fun t ↦ pen (x+t*u)) = fun t ↦ slope (x+t*u)*u from
    funext fun t ↦ (hd t).deriv]
  simpa [Function.comp_def,mul_assoc,sq] using ((slope_D _).comp 0 (ha 0)).mul_const u

end Saddle.Hard
