import Saddle.Exterior

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

def X (u : V d) : Pt d := pair u 0
def Y (v : V d) : Pt d := pair 0 v
theorem split (z : Pt d) : z = X z.fst + Y z.snd := by
  apply same_pair <;> simp [X,Y,pair]

theorem xnorm (u : V d) : ‖X u‖ = ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [X,pair]
theorem ynorm (u : V d) : ‖Y u‖ = ‖u‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [Y,pair]

theorem xline (z : Pt d) (u : V d) (t : ℝ) :
    z+t • X u = pair (z.fst+t • u) z.snd := by
  apply same_pair <;> simp [X,pair]
theorem yline (z : Pt d) (u : V d) (t : ℝ) :
    z+t • Y u = pair z.fst (z.snd+t • u) := by
  apply same_pair <;> simp [Y,pair]

theorem base_jet (z v : Pt d) :
    Jet (fun t : ℝ ↦ baseline (z+t • v)) (2*⟪z.fst,v.fst⟫-2*⟪z.snd,v.snd⟫)
      (2*‖v.fst‖^2-2*‖v.snd‖^2) :=
  (norm_jet _ _).sub (norm_jet _ _)

theorem base_blocks (z : Pt d) (u v : V d) :
    Hess baseline z (X u) (X u) = 2*‖u‖^2 ∧ Hess baseline z (Y v) (Y v) = -(2*‖v‖^2) ∧
    Hess baseline z (X u) (Y v) = 0 := by
  have he (w : Pt d) := ((hess_jet sm_base z w).unique (base_jet z w)).2
  have hp := polar sm_base z (X u) (Y v)
  rw [he,he] at hp
  rw [he,he]
  simp [X,Y,pair] at hp ⊢
  linarith

theorem mono_slope {g : E → E} {f : E → ℝ} (hm : Normalization.Models f g 1 a)
    (ha : 0 ≤ a) (x v : E) {s : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ ⟪g (x+t • v),v⟫) s 0) :
    ‖v‖^2 ≤ s ∧ s ≤ a*‖v‖^2 := by
  have hl := hd.tendsto_slope_zero_right
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖v‖^2 ≤ t⁻¹ • (⟪g (x+(0+t) • v),v⟫ - ⟪g (x+(0:ℝ) • v),v⟫) ∧
      t⁻¹ • (⟪g (x+(0+t) • v),v⟫ - ⟪g (x+(0:ℝ) • v),v⟫) ≤ a*‖v‖^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    simp only [zero_add,zero_smul,add_zero,smul_eq_mul,← inner_sub_left]
    have h1 := (hm x (x+t • v)).1
    have h2 := (hm (x+t • v) x).1
    rw [add_sub_cancel_left,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le] at h1
    rw [show x-(x+t • v) = -(t • v) by abel,inner_neg_right,real_inner_smul_right,norm_neg,
      norm_smul,Real.norm_of_nonneg ht.le] at h2
    constructor
    · rw [le_inv_mul_iff₀ ht,inner_sub_left]
      apply le_of_mul_le_mul_left _ ht
      linarith only [h1,h2]
    · have h3 := models_lip hm zero_le_one ha (x+t • v) x
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le] at h3
      rw [inv_mul_le_iff₀ ht]
      apply (le_abs_self _).trans
      apply (abs_real_inner_le_norm _ _).trans
      linarith only [mul_le_mul_of_nonneg_right h3 (norm_nonneg v)]
  exact ⟨ge_of_tendsto hl (he.mono fun _ h ↦ h.1),le_of_tendsto hl (he.mono fun _ h ↦ h.2)⟩

theorem mixed_slope {g : E → E} (h : ∀ x y, ‖g x-g y‖ ≤ c*‖x-y‖) (x u v : E) {s : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ ⟪g (x+t • v),u⟫) s 0) : |s| ≤ c*‖u‖*‖v‖ := by
  apply le_of_tendsto hd.tendsto_slope_zero_right.abs
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul,← inner_sub_left,abs_mul,abs_inv,
    abs_of_pos ht]
  rw [inv_mul_le_iff₀ ht]
  apply (abs_real_inner_le_norm _ _).trans
  have hh := h (x+t • v) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le] at hh
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg u)]
end Sample
end Saddle.Hard
