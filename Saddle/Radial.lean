import Saddle.LogCut

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


variable {a b A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_jet (x z : E) : Jet (fun t : ℝ ↦ ‖x+t • z‖^2) (2*⟪x,z⟫) (2*‖z‖^2) := by
  have he (t : ℝ) : ‖x+t • z‖^2 = ‖x‖^2 + t*(2*⟪x,z⟫) + t^2*‖z‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
  have ht : Jet (fun t : ℝ ↦ t) 1 0 := by simpa using Jet.affine 0 1
  have hh := (Jet.affine (‖x‖^2) (2*⟪x,z⟫)).add (ht.sqr.mul (Jet.const (‖z‖^2)))
  simp only [he]
  convert! hh using 1 <;> ring

theorem derivative_arith (h : Caps a b) (hh : 1 ≤ H) {r s p u v : ℝ}
    (hr : 0 < r) (_hs : 0 ≤ s) (hp : |p| ≤ r*s) (hu : |u| ≤ a) (hv : |v| ≤ b) :
    let l := 2*p/r^2/(2*H)
    let w := (2*s^2*r^2-2*p*(2*p))/(r^2)^2/(2*H)
    |-(u*l)| * (H*r) ≤ a*s ∧ |-(v*l*l+u*w)| * (H*r^2) ≤ (a+b)*s^2 := by
  intro l w
  have hH : 0 < H := by linarith
  have hl : |l| * (H*r) ≤ s := by
    unfold l
    rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < 2*H),abs_of_pos (by positivity : 0 < r^2),
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    field_simp
    linarith
  have hw : |w| * (H*r^2) ≤ s^2 := by
    have hc := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,mul_pow] at hc
    unfold w
    rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < 2*H),abs_of_pos (by positivity : 0 < (r^2)^2)]
    field_simp
    rw [abs_le]
    constructor <;> linarith [sq_nonneg p]
  have hl' : |l|^2*(H*r^2) ≤ s^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hl 2)
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
      (sq_nonneg _)
  rw [abs_neg,abs_mul,mul_assoc,abs_neg]
  refine ⟨mul_le_mul hu hl (by positivity) h.a0,?_⟩
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity : 0 ≤ H*r^2)).trans
  rw [abs_mul,abs_mul,abs_mul,add_mul,mul_assoc |v|,← sq,mul_assoc,mul_assoc |u|,
    add_comm a b,add_mul]
  exact add_le_add (mul_le_mul hv hl' (by positivity) h.b0)
    (mul_le_mul hu hw (by positivity) h.a0)

/-- Both derivatives on every line, with the constants in the cutoff lemma.
The zero radius case is covered by local constancy. -/
theorem radial (h : Caps a b) (hh : 1 ≤ H) (ha : 0 < A) (x v : E) :
    ∃ c e : ℝ, Jet (fun t : ℝ ↦ cutoff A H (‖x+t • v‖^2)) c e ∧
      |c| * (H*‖x‖) ≤ a*‖v‖ ∧ |e| * (H*‖x‖^2) ≤ (a+b)*‖v‖^2 := by
  have hp : 0 < H := by linarith
  let f := fun t : ℝ ↦ ‖x+t • v‖^2
  have hf := norm_jet x v
  have he : f 0 = ‖x‖^2 := by simp [f]
  have hd := ((cutoff_smooth (n:=1) ha hp).differentiable (by simp)).comp hf.diff
  rcases (norm_nonneg x).eq_or_lt with hz|hz
  · have hs : (fun t ↦ cutoff A H (f t)) =ᶠ[𝓝 0] fun _ ↦ (1:ℝ) := by
      have hh' : f 0 < A^2 := by rw [he,← hz];nlinarith
      filter_upwards [hf.first.continuousAt.eventually (gt_mem_nhds hh')] with t ht
      exact inside ha hp (le_of_lt ht)
    refine ⟨0,0,⟨hd,(hasDerivAt_const _ _).congr_of_eventuallyEq hs,?_⟩,?_,?_⟩
    · exact (Jet.const 1).second.congr_of_eventuallyEq hs.deriv
    · simpa using mul_nonneg h.a0 (norm_nonneg v)
    · simpa using mul_nonneg (add_nonneg h.a0 h.b0) (sq_nonneg ‖v‖)
  · have ht : 0 < ‖x+(0:ℝ) • v‖^2 := by simpa using sq_pos_of_pos hz
    refine ⟨_,_,⟨hd,cutoff_first hf.first ha hp ht,cutoff_second hf ha hp ht⟩,?_⟩
    simp only [zero_smul,add_zero]
    exact derivative_arith h hh hz (norm_nonneg v) (abs_real_inner_le_norm x v) (h.d1 _) (h.d2 _)
end Sample
end Saddle.Hard
