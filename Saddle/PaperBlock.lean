import Saddle.Witness
noncomputable section
namespace Saddle.Hard.LocalBlock
open Real Filter Finset Saddle.Chain Saddle.Curvature Saddle.Resisting Saddle.Oracle
open scoped Topology RealInnerProductSpace ContDiff

variable {r : ℕ} {C : ℝ}

abbrev Space (r : ℕ) := V (r+1)

def pad (x : Space r) (i : ℕ) := if hi : i < r+1 then x ⟨i,hi⟩ else 0
def G (M : ℝ) (x y : Space r) := block M r (pad x) (pad y)
def field (M : ℝ) (x y : Space r) := gradient (fun a ↦ G M a y) x
def potential (x : Space r) := U r (pad x)

theorem pad_mass (x : Space r) : mass r (pad x) = ‖x‖^2 := by
  rw [mass,← Fin.sum_univ_eq_sum_range,EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ ↦ by simp only [pad, dif_pos i.isLt,Real.norm_eq_abs,sq_abs]

theorem pad_sub (x y : Space r) : pad x - pad y = pad (x-y) := by
  ext i; simp only [pad,Pi.sub_apply]; split <;> simp

theorem pad_line (x z : Space r) (t : ℝ) : pad (x+t • z) = line (pad x) (pad z) t := by
  ext i; simp only [pad,line]; split <;> simp

theorem sm_pad {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {x : Z → Space r} (hx : ContDiff ℝ n x) : Design.Sm n (fun z ↦ pad (x z)) := by
  intro i
  by_cases hi : i < r+1
  · simp only [pad,dif_pos hi]
    exact (EuclideanSpace.proj (𝕜 := ℝ) ⟨i,hi⟩).contDiff.comp hx
  · simp only [pad,dif_neg hi]; exact contDiff_const

theorem smooth (M : ℝ) : ContDiff ℝ ∞ (fun z : Space r × Space r ↦ G M z.1 z.2) :=
  contDiff_infty.mpr fun _ ↦ Design.sm_block M r (sm_pad contDiff_fst) (sm_pad contDiff_snd)

theorem field_at (M : ℝ) (x y : Space r) : HasGradientAt (fun a ↦ G M a y) (field M x y) x :=
  ((Design.sm_block M r (sm_pad (n := 1) contDiff_id) (sm_pad (x := fun _ ↦ y) contDiff_const)
    ).differentiable (by simp) x).hasGradientAt

theorem representation (M : ℝ) (x y z : Space r) :
    ⟪field M x y,z⟫ = B1 M r (pad x) (pad y) (pad z) := by
  have ht := line_derivative (field_at M · y) x z 0
  simp only [zero_smul,add_zero,G,pad_line] at ht
  exact ht.unique (block_jet _ _ _ _ _).first

theorem models (hc : Bounds C) (hr : 2 ≤ r) (y : Space r) :
    Normalization.Models (fun x ↦ G (100*C) x y) (fun x ↦ field (100*C) x y)
      0 (14352*(100*C)*r^2) := by
  apply line_models (field_at _ · y)
  intro x z
  have hb := block_bound hc hr (pad x) (pad y) (pad z)
  rw [pad_mass] at hb
  simp only [G,pad_line,zero_mul]
  exact ⟨_,_,block_jet _ _ _ _ _,hb⟩

theorem cross (hc : Bounds C) (hr : 2 ≤ r) (x y w : Space r) :
    ‖field (100*C) x y - field (100*C) x w‖ ≤ C*‖y-w‖ := by
  let z := field (100*C) x y - field (100*C) x w
  have he := mixed_local hc (by omega : 0 < r) (100*C) (pad x) (pad y) (pad w) (pad z)
  rw [← representation,← representation,← inner_sub_left, pad_sub,pad_mass,pad_mass,
    sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)] at he
  change |⟪z,z⟫| ≤ _ at he
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq,← mul_assoc] at he
  rcases (norm_nonneg z).eq_or_lt with h|h
  · exact h.ge.trans (mul_nonneg (zero_le_one.trans hc.one) (norm_nonneg _))
  · exact le_of_mul_le_mul_right he h

theorem op_bound {f : Space r → Space r} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y, ‖f x - f y‖ ≤ L*‖x-y‖) (x : Space r) : ‖fderiv ℝ f x‖ ≤ L :=
  norm_fderiv_le_of_lipschitz ℝ (show LipschitzWith ⟨L,hL⟩ f from
    lipschitzWith_iff_norm_sub_le.mpr h)

end Saddle.Hard.LocalBlock
