import Saddle.Directional

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}
variable {f : V d → V d → ℝ} {g h : V d → V d → V d}

theorem full_sm (hf : Good a b c f g h) (l : ℕ) : ContDiff ℝ l (fn f) :=
  (hf.sm _).comp (sm_fst.prodMk sm_snd)
theorem full_DX (hf : Good a b c f g h) (z : Pt d) (v : V d) :
    Ds (fn f) z (X v) = ⟪g z.fst z.snd,v⟫ := by
  have he := (hess_jet (full_sm hf 2) z (X v)).first
  simp only [xline] at he
  have hu := line_derivative (hf.x.diff z.snd) z.fst v 0
  simp only [zero_smul,add_zero] at hu
  exact he.unique hu

theorem full_DY (hf : Good a b c f g h) (z : Pt d) (v : V d) :
    Ds (fn f) z (Y v) = -⟪h z.snd z.fst,v⟫ := by
  have he := (hess_jet (full_sm hf 2) z (Y v)).first
  simp only [yline] at he
  have hu := line_derivative (hf.y.diff z.fst) z.snd v 0
  simp only [zero_smul,add_zero] at hu
  exact neg_eq_iff_eq_neg.mp (he.neg.unique hu)

theorem full_H (hf : Good a b c f g h) (ha : 1 ≤ a) (hb : 1 ≤ b) (z : Pt d) (u v : V d) :
    (‖u‖^2 ≤ Hess (fn f) z (X u) (X u) ∧ Hess (fn f) z (X u) (X u) ≤ a*‖u‖^2) ∧
    (‖v‖^2 ≤ -Hess (fn f) z (Y v) (Y v) ∧ -Hess (fn f) z (Y v) (Y v) ≤ b*‖v‖^2) ∧
    |Hess (fn f) z (X u) (Y v)| ≤ c*‖u‖*‖v‖ := by
  have h1 := test_deriv (full_sm hf 2) z (X u) (X u) 0
  have h2 := (test_deriv (full_sm hf 2) z (Y v) (Y v) 0).neg
  have h3 := test_deriv (full_sm hf 2) z (Y v) (X u) 0
  simp only [zero_smul,add_zero,full_DX hf,full_DY hf,xline,yline] at h1 h2 h3
  change HasDerivAt (fun t : ℝ ↦ - -⟪h (z.snd+t • v) z.fst,v⟫) _ _ at h2
  simp only [neg_neg] at h2
  rw [hess_sym (full_sm hf 2) z (X u) (Y v)]
  exact ⟨mono_slope (hf.x.model z.snd) (by linarith) z.fst u h1,
    mono_slope (hf.y.model z.fst) (by linarith) z.snd v h2,
    mixed_slope (g:=g z.fst) (hf.x.cross z.fst) z.snd u v h3⟩

theorem res_sm (hf : Good a b c f g h) (n : ℕ) : ContDiff ℝ n (residual f) :=
  (contDiff_const.mul ((full_sm hf n).sub contDiff_const)).sub sm_base

theorem res_derivatives (hf : Good a b c f g h) (z v : Pt d) :
    Ds (residual f) z v = 2*Ds (fn f) z v - Ds baseline z v ∧
    Hess (residual f) z v v = 2*Hess (fn f) z v v - Hess baseline z v v := by
  have he := (hess_jet (res_sm hf 2) z v).unique
    ((((hess_jet (full_sm hf 2) z v).sub (Jet.const (fn f 0))).scale 2).sub (hess_jet sm_base z v))
  simpa only [sub_zero] using he

theorem res_H (hf : Good a b c f g h) (z u v : Pt d) :
    Hess (residual f) z u v = 2*Hess (fn f) z u v - Hess baseline z u v := by
  have he := polar (res_sm hf 2) z u v
  rw [(res_derivatives hf z _).2,(res_derivatives hf z _).2] at he
  linarith only [he,polar (full_sm hf 2) z u v,polar sm_base z u v]

def ceiling (a b c : ℝ) := 2*a+2*b+4*c

theorem initial (hf : Good a b c f g h) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    Control (ceiling a b c) (2*a-2) (2*b-2) (2*c) 0 (residual f) := by
  have hu (z : Pt d) (u v : V d) :
      (0 ≤ Hess (residual f) z (X u) (X u) ∧
        Hess (residual f) z (X u) (X u) ≤ (2*a-2)*‖u‖^2) ∧
      (0 ≤ -Hess (residual f) z (Y v) (Y v) ∧
        -Hess (residual f) z (Y v) (Y v) ≤ (2*b-2)*‖v‖^2) ∧
      |Hess (residual f) z (X u) (Y v)| ≤ 2*c*‖u‖*‖v‖ := by
    obtain ⟨h1,h2,h3⟩ := full_H hf ha hb z u v
    obtain ⟨h4,h5,h6⟩ := base_blocks z u v
    rw [res_H hf,res_H hf,res_H hf,h4,h5,h6,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact ⟨⟨by linarith only [h1],by linarith only [h1]⟩,
      ⟨by linarith only [h2],by linarith only [h2]⟩,by linarith only [h3]⟩
  refine ⟨res_sm hf 2,polarized_bound (res_sm hf 2) (by unfold ceiling;linarith) ?_,?_,?_,?_⟩
  · intro z v
    have hh := hu z v.fst v.snd
    have hd : Hess (residual f) z v v =
        Hess (residual f) z (X v.fst) (X v.fst) + Hess (residual f) z (Y v.snd) (Y v.snd) +
        2*Hess (residual f) z (X v.fst) (Y v.snd) := by
      conv_lhs => rw [split v]
      have he := hess_sym (res_sm hf 2) z (Y v.snd) (X v.fst)
      simp only [Hess,map_add,add_apply] at *
      linarith only [he]
    rw [hd,abs_le,WithLp.prod_norm_eq_of_L2,sq_sqrt (by positivity),ceiling]
    have h1 : 0 ≤ a*‖v.snd‖^2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ b*‖v.fst‖^2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left (sq_nonneg (‖v.fst‖-‖v.snd‖)) hc
    constructor <;> linarith only [hh.1,hh.2.1,abs_le.mp hh.2.2,h1,h2,h3,
      mul_nonneg hc (sq_nonneg ‖v.snd‖),mul_nonneg hc (sq_nonneg ‖v.fst‖),
      mul_nonneg (by linarith : 0 ≤ a) (sq_nonneg ‖v.fst‖),
      mul_nonneg (by linarith : 0 ≤ b) (sq_nonneg ‖v.snd‖),sq_nonneg ‖v.fst‖,sq_nonneg ‖v.snd‖]
  · intro z v hv
    have he : v = X v.fst := same_pair rfl hv
    rw [he,xnorm,zero_mul,neg_zero,add_zero]
    exact (hu z v.fst 0).1
  · intro z v hv
    have he : v = Y v.snd := same_pair hv rfl
    rw [he,ynorm,zero_mul,neg_zero,add_zero]
    exact (hu z 0 v.snd).2.1
  · intro z u v hx hy
    rw [show u = X u.fst from same_pair rfl hx,show v = Y v.snd from same_pair hy rfl,xnorm,ynorm,add_zero]
    exact (hu z u.fst v.snd).2.2
end Sample
end Saddle.Hard
