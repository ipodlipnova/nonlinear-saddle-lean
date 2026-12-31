import Saddle.Potential

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

structure Bounds (C : ℝ) : Prop where
  one : 1 ≤ C
  patch : ∀ p u v, |iteratedFDeriv ℝ 2 regularPatch p ![u,v]| ≤ C*(len3 u * len3 v)
  phi : ∀ p u v, |iteratedFDeriv ℝ 2 Phi p ![u,v]| ≤ C*(len4 u * len4 v)

theorem exists_bounds : ∃ C, Bounds C := by
  obtain ⟨C,h1,h2,h3⟩ := euclidean_bound
  exact ⟨C,h1,h2,h3⟩

theorem Jet.same {f g : ℝ → ℝ} {a b c d : ℝ}
    (h : Jet f a b) (k : Jet g c d) (he : f =ᶠ[𝓝 0] g) : a = c ∧ b = d := by
  exact ⟨h.first.unique (k.first.congr_of_eventuallyEq he),
    h.second.unique (k.second.congr_of_eventuallyEq he.deriv)⟩

def endpoint (r : ℕ) (x y : Seq) : Quad := (x 0,y 0,x r,y r)
def dir (r : ℕ) (h : Seq) : Quad := (h 0,0,h r,0)
def phi1 (z v : Quad) := fderiv ℝ Phi z v
def phi2 (z v : Quad) := iteratedFDeriv ℝ 2 Phi z ![v,v]

theorem phi_jet (a b u v i j : ℝ) :
    Jet (fun t ↦ coupling (a+t*i) b (u+t*j) v)
      (phi1 (a,b,u,v) (i,0,j,0)) (phi2 (a,b,u,v) (i,0,j,0)) := by
  have hj := Jet.along (F := Phi) (coupling_smooth 2) (a,b,u,v) (i,0,j,0)
  simpa [Phi,phi1,phi2, Prod.smul_mk] using hj

theorem outer_identity {a b u v : ℝ} (h : 16 < a^2+b^2+u^2+v^2) (i j : ℝ) :
    phi2 (a,b,u,v) (i,0,j,0) =
      iteratedFDeriv ℝ 2 regularPatch (a-u,b-v,u) ![(i-j,0,j),(i-j,0,j)] -
      iteratedFDeriv ℝ 2 regularPatch (b-v,a-u,v) ![(0,i-j,0),(0,i-j,0)] := by
  have h1 := Jet.along (regularPatch_smooth 2) (a-u,b-v,u) (i-j,0,j)
  have h2 := Jet.along (regularPatch_smooth 2) (b-v,a-u,v) (0,i-j,0)
  have h3 := ((((Jet.affine a i).mul (Jet.const v)).sub
    ((Jet.affine u j).mul (Jet.const b))).add h1).sub h2
  have he : ContinuousAt (fun t : ℝ ↦ (a+t*i)^2+b^2+(u+t*j)^2+v^2) 0 := by fun_prop
  have hh := (phi_jet a b u v i j).same h3 (by
    filter_upwards [(continuousAt_const (y := (16:ℝ))).eventually_lt he (by simpa)] with t ht
    have hg : 4 ≤ √((a+t*i)^2+b^2+(u+t*j)^2+v^2) :=
      le_sqrt_of_sq_le (by linarith)
    rw [coupling,outerGate,smoothTransition.one_of_one_le (by linarith), one_mul]
    simp [cropped, regularPatch, Prod.smul_mk, show a+t*i-(u+t*j) = a-u+t*(i-j) by ring])
  simpa using hh.2

theorem patch_zero2 {s t u : ℝ} (hs : s^2 < 64*u^2) (i j : ℝ) :
    iteratedFDeriv ℝ 2 regularPatch (s,t,u) ![(i,0,j),(i,0,j)] = 0 := by
  have hj := Jet.along (regularPatch_smooth 2) (s,t,u) (i,0,j)
  have h : ContinuousAt (fun z : ℝ ↦ (s+z*i)^2) 0 := by fun_prop
  have h' : ContinuousAt (fun z : ℝ ↦ 64*(u+z*j)^2) 0 := by fun_prop
  apply (hj.same (Jet.const 0) ?_).2
  filter_upwards [h.eventually_lt h' (by simpa)] with z hz
  simp [regularPatch,Prod.smul_mk,patch_off hz.le]

variable {r : ℕ} {C : ℝ}

theorem floor_simple (r : ℕ) (x h : Seq) :
    diffEnergy r h + gap1 r x h^2 ≤ U2 r x h := by
  linarith only [curvature_floor r x h,
    mul_nonneg (bump_range (x 0)).1 (sq_nonneg (h 0)),
    mul_nonneg (bump_range (x r)).1 (sq_nonneg (h r))]

theorem support_bound (hr : 0 < r) (x h : Seq) (hx : 64*x r^2 ≤ (x 0-x r)^2) :
    h r^2 ≤ 49 * U2 r x h := by
  have hq := endpoint_displacement hr x
  have hu := endpoint_displacement hr h
  have hd := rad_pos r x
  have hratio : x 0 ≤ (3/4) * radius r x := by
    have he : 64*x 0^2 ≤ 81*diffEnergy r x := by
      linarith only [sq_nonneg (x 0-x r-8*x r),hx,hq]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rad_sq]; linarith only [he,energy_pos r x]
  have hw : (dotD r x h/radius r x)^2 ≤ diffEnergy r h := by
    rw [div_pow,div_le_iff₀ (pow_pos hd _),rad_sq]
    linarith only [dot_bound r x h,energy_pos r h,
      mul_nonneg (energy_pos r h) (sq_nonneg (x 0))]
  have hg : (1-x 0/radius r x)*h 0 = dotD r x h/radius r x - gap1 r x h := by
    unfold gap1 rad1; ring
  have hc : 1/4 ≤ 1 - x 0/radius r x := by
    have := (div_le_iff₀ hd).mpr hratio
    linarith
  have he : h 0^2 ≤ 32*U2 r x h := by
    have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hc 2)
      (sq_nonneg (h 0))
    rw [← mul_pow,← mul_pow,hg] at hs
    linarith only [hs,floor_simple r x h,hw,sq_nonneg (dotD r x h/radius r x+gap1 r x h)]
  linarith only [energy_pos r h,sq_nonneg (h 0 + 6*(h 0-h r)),he,hu,floor_simple r x h,sq_nonneg (gap1 r x h)]

theorem patch_diag (hc : Bounds C) (a b u i j k : ℝ) :
    |iteratedFDeriv ℝ 2 regularPatch (a,b,u) ![(i,j,k),(i,j,k)]| ≤ C*(i^2+j^2+k^2) := by
  have h := hc.patch (a,b,u) (i,j,k) (i,j,k)
  unfold len3 at h
  rw [Real.mul_self_sqrt (by dsimp; positivity)] at h
  exact h

theorem domination (hc : Bounds C) (hr : 0 < r) (x y h : Seq) :
    |phi2 (endpoint r x y) (dir r h)| ≤ 51 * C * U2 r x h := by
  have hn := zero_le_one.trans hc.one
  have hu := floor_simple r x h
  have hd := endpoint_displacement hr h
  have hz : 0 ≤ U2 r x h := by linarith [energy_pos r h,sq_nonneg (gap1 r x h)]
  rcases le_or_gt (x 0^2 + y 0^2 + x r^2 + y r^2) 16 with hi|hi
  · have hs := curvature_floor r x h
    rw [bump_one (by linarith [sq_nonneg (y 0),sq_nonneg (x r),sq_nonneg (y r)] :
        x 0^2 ≤ 16),bump_one (by linarith [sq_nonneg (y 0),sq_nonneg (x 0),sq_nonneg (y r)] :
        x r^2 ≤ 16)] at hs
    apply (hc.phi _ _ _).trans
    simp only [dir,len4,zero_pow (by decide : 2 ≠ 0),add_zero]
    rw [Real.mul_self_sqrt (by positivity)]
    rw [mul_comm 51 C, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hn
    linarith only [hs,energy_pos r h,sq_nonneg (gap1 r x h),hz]
  · unfold endpoint dir
    rw [outer_identity hi]
    apply (abs_sub _ _).trans
    have hv := patch_diag hc (y 0-y r) (x 0-x r) (y r) 0 (h 0-h r) 0
    have hv' : C*(0^2+(h 0-h r)^2+0^2) ≤ C*U2 r x h := by
      apply mul_le_mul_of_nonneg_left _ hn; linarith [sq_nonneg (gap1 r x h)]
    have hw : C*U2 r x h ≤ 51*C*U2 r x h := by linarith only [mul_nonneg hn hz]
    rcases lt_or_ge ((x 0-x r)^2) (64*x r^2) with h0|h0
    · rw [patch_zero2 h0,abs_zero,zero_add]; exact hv.trans (hv'.trans hw)
    · apply (add_le_add (patch_diag hc _ _ _ _ _ _) (hv.trans hv')).trans
      rw [← mul_add, mul_comm 51 C, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hn
      linarith only [hd,hu,sq_nonneg (gap1 r x h),support_bound hr x h h0]

end Saddle.Hard
