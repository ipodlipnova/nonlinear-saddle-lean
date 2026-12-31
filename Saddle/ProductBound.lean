import Saddle.Hessian

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

theorem step_bound {r s D d e p : ℝ} (_h : Caps a b) (hh : 1 ≤ H) (_hr : 0 ≤ r)
    (hs : 0 ≤ s) (hm : 0 ≤ M) (hD : |D| ≤ 4*M*r^2) (hd : |d| ≤ 4*M*r*s)
    (hp : |p| * (H*r) ≤ a*s) (he : |e| * (H*r^2) ≤ (a+b)*s^2)
    (hb : (12*a+4*b)*M ≤ δ*H) : |e*D + 2*p*d| ≤ δ*s^2 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < H)
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by linarith : 0 ≤ H)).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he' := mul_le_mul_of_nonneg_left hD (abs_nonneg e)
  have hp' := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*|p|)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add he' hp') (by linarith : 0 ≤ H),
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*M),
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 8*M*s),
    mul_le_mul_of_nonneg_right hb (sq_nonneg s)]

variable {W : E → ℝ}
def NearForm (F G W : E → ℝ) (x : E) (t δ : ℝ) :=
  ∀ u v, |Hess W x u v - ((1-t)*Hess F x u v + t*Hess G x u v)| ≤ δ*‖u‖*‖v‖

theorem form_close (hf : C2 F) (hg : C2 G) (hw : C2 W) {x : E} {t : ℝ} (hd : 0 ≤ δ)
    (h : ∀ v, |Hess W x v v - ((1-t)*Hess F x v v + t*Hess G x v v)| ≤ δ*‖v‖^2) :
    NearForm F G W x t δ := by
  intro u v
  refine form_bound (fun r s ↦ Hess W x r s - ((1-t)*Hess F x r s + t*Hess G x r s))
    u v hd ?_ ?_ (fun _ _ ↦ h _)
  · intro r s
    have hh {Z : E → ℝ} (hz : C2 Z) :
        Hess Z x (r • u+s • v) (r • u+s • v)-Hess Z x (r • u-s • v) (r • u-s • v) =
        4*r*s*Hess Z x u v := by
      rw [polar hz]
      simp only [Hess,map_smul,smul_apply,smul_eq_mul];ring
    linarith only [hh hw, congrArg ((1-t)*·) (hh hf),congrArg (t*·) (hh hg)]
  · simp only [norm_eq_zero]
    rintro (rfl|rfl) <;> simp [Hess]

def blend (F G φ : E → ℝ) (x : E) := F x + φ x*(G x-F x)
theorem blend_close (hf : C2 F) (hg : C2 G) {φ : E → ℝ} (hp : C2 φ) {x : E}
    (h : Caps a b) (hh : 1 ≤ H) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hb : (12*a+4*b)*M ≤ δ*H)
    (hφ : ∀ v, ∃ r, 0 ≤ r ∧ |Ds φ x v| * (H*r) ≤ a*‖v‖ ∧
      |Hess φ x v v| * (H*r^2) ≤ (a+b)*‖v‖^2 ∧
      |G x-F x| ≤ 4*M*r^2 ∧ |Ds G x v-Ds F x v| ≤ 4*M*r*‖v‖) :
    NearForm F G (blend F G φ) x (φ x) δ := by
  have hw : C2 (blend F G φ) := hf.add (hp.mul (hg.sub hf))
  apply form_close hf hg hw hd
  intro v
  have hj := (hess_jet hw x v).unique ((hess_jet hf x v).add
    ((hess_jet hp x v).mul ((hess_jet hg x v).sub (hess_jet hf x v))))
  simp only [zero_smul,add_zero] at hj
  obtain ⟨r,hr,h1,h2,h3,h4⟩ := hφ v
  rw [hj.2]
  convert! step_bound h hh hr (norm_nonneg v) hm h3 h4 h1 h2 hb using 2
  ring

theorem flat_gap (hf : C2 F) (hg : C2 G)
    (h1 : ∀ x u v, |Hess F x u v| ≤ M*‖u‖*‖v‖)
    (h2 : ∀ x u v, |Hess G x u v| ≤ M*‖u‖*‖v‖)
    (hm : 0 ≤ M) (x y : E) (hr : G y = F y)
    (hd : ∀ v, |Ds G y v-Ds F y v| ≤ M*‖x-y‖*‖v‖) (v : E) :
    |G x - F x| ≤ 4*M*‖x-y‖^2 ∧ |Ds G x v - Ds F x v| ≤ 4*M*‖x-y‖*‖v‖ := by
  have hu (z : E) (hz : ‖z-y‖ ≤ ‖x-y‖) (u : E) :
      |Ds G z u - Ds F z u| ≤ 4*M*‖x-y‖*‖u‖ := by
    have h3 := diff_bound hf h1 z y u
    have h4 := diff_bound hg h2 z y u
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hm) (norm_nonneg u)
    have h6 : 0 ≤ M*‖x-y‖*‖u‖ := by positivity
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h3,abs_le.mp h4,h5,h6,abs_le.mp (hd u)]
  refine ⟨?_,hu x le_rfl v⟩
  have hline {Z : E → ℝ} (h : C2 Z) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Z (y+s • (x-y))) (Ds Z (y+t • (x-y)) (x-y)) t := by
    have hl : HasDerivAt (fun s : ℝ ↦ y + s • (x-y)) (x-y) t := by
      simpa using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
    exact (h.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hl
  obtain ⟨t,ht,ht',he⟩ := mvt _ _ (fun t ↦ (hline hg t).sub (hline hf t))
  simp only [Pi.sub_apply,one_smul,zero_smul,add_zero,add_sub_cancel,hr,sub_self,sub_zero] at he
  rw [he,sq,← mul_assoc]
  apply hu
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_le_of_le_one_left (norm_nonneg _) ht'.le

end Sample
end Saddle.Hard
