import Saddle.Simulation
import Mathlib.Probability.Distributions.Uniform
import Mathlib.GroupTheory.Perm.Fin
import Saddle.Lower

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R η ε : ℝ}


abbrev Perm (d : ℕ) := Equiv.Perm (Fin d)
abbrev World (d : ℕ) := Perm d × Perm d
scoped instance (d : ℕ) : MeasurableSpace (Perm d) := ⊤
scoped instance (d : ℕ) : MeasurableSingletonClass (Perm d) := ⟨fun _ ↦ trivial⟩
def law (d : ℕ) : Measure (World d) := (PMF.uniformOfFintype (World d)).toMeasure
instance prob (d : ℕ) : IsProbabilityMeasure (law d) := by unfold law;infer_instance

def same (k : ℕ) (u v : World d) := ∀ i : Fin d, i.val < k → u.1 i = v.1 i ∧ u.2 i = v.2 i
def Known {α : Type} (k : ℕ) (x : World d → α) := ∀ u v, same k u v → x u = x v

def col (u : World d) (z : Point (V d)) (i : ℕ) : ℝ :=
  if hi : i < d then z.fst (u.1 ⟨i,hi⟩)^2 + z.snd (u.2 ⟨i,hi⟩)^2 else 0

def hidden (m k : ℕ) (u : World d) (z : Point (V d)) :=
  ∑ i ∈ Ico k (m+1), col u z i

theorem col_nn (u : World d) (z : Point (V d)) (i : ℕ) : 0 ≤ col u z i := by
  unfold col;split <;> positivity

theorem energy (u : World d) (z : Point (V d)) :
    ∑ i ∈ range d, col u z i = ‖z‖^2 := by
  rw [← Fin.sum_univ_eq_sum_range,WithLp.prod_norm_eq_of_L2,sq_sqrt (by positivity)]
  have he (σ : Perm d) (v : V d) : ∑ i, v (σ i)^2 = ‖v‖^2 := by
    simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] using
      Equiv.sum_comp σ (fun i ↦ v i^2)
  simp only [col,dif_pos (Fin.isLt _),sum_add_distrib,he]

theorem subset_energy (s : Finset ℕ) (hs : s ⊆ range d) (u : World d) (z : Point (V d)) :
    ∑ i ∈ s, col u z i ≤ ‖z‖^2 := by
  rw [← energy u]
  exact sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ col_nn _ _ i)

theorem exchange (v : World d ≃ World d) (f : World d → ℝ) :
    ∫ u, f (v u) ∂law d = ∫ u, f u ∂law d := by
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  refine Fintype.sum_equiv v _ _ fun u ↦ ?_
  simp only [measureReal_def,law,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]

variable {x : World d → Point (V d)}
theorem one_column (hx : Known k x) {i j : ℕ} (hi : i ∈ Ico k d) (hj : j ∈ Ico k d) :
    ∫ u, col u (x u) i ∂law d = ∫ u, col u (x u) j ∂law d := by
  obtain ⟨hil,hiu⟩ := mem_Ico.mp hi
  obtain ⟨hjl,hju⟩ := mem_Ico.mp hj
  let τ : Perm d := Equiv.swap ⟨i,hiu⟩ ⟨j,hju⟩
  let v : World d ≃ World d := Equiv.mulRight (τ,τ)
  have he (u) : x (v u) = x u := by
    apply hx
    intro l hl
    have h1 : l ≠ ⟨i,hiu⟩ := fun h ↦ by have := congrArg Fin.val h;dsimp at this;omega
    have h2 : l ≠ ⟨j,hju⟩ := fun h ↦ by have := congrArg Fin.val h;dsimp at this;omega
    change u.1 (τ l) = _ ∧ u.2 (τ l) = _
    rw [show τ l = l from Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ⟨rfl,rfl⟩
  rw [← exchange v (fun u ↦ col u (x u) i)]
  apply integral_congr_ae
  filter_upwards with u
  rw [he,col,col,dif_pos hiu,dif_pos hju]
  change (x u).fst (u.1 (τ ⟨i,hiu⟩))^2 + (x u).snd (u.2 (τ ⟨i,hiu⟩))^2 = _
  rw [show τ ⟨i,hiu⟩ = ⟨j,hju⟩ from Equiv.swap_apply_left _ _]

theorem exact_average (hx : Known k x) (hk : k ≤ m+1) (hm : m+1 ≤ d) (hd : k < d) :
    (∫ u, hidden m k u (x u) ∂law d) =
      fraction m d k * ∫ u, (∑ i ∈ Ico k d, col u (x u) i) ∂law d := by
  have he (b : ℕ) (hkb : k ≤ b) (hbd : b ≤ d) :
      (∫ u, (∑ i ∈ Ico k b, col u (x u) i) ∂law d) =
        ((b:ℝ)-k) * ∫ u, col u (x u) k ∂law d := by
    rw [integral_finsetSum _ (fun i _ ↦ Integrable.of_finite)]
    rw [sum_congr rfl (fun i hi ↦ one_column hx (Ico_subset_Ico le_rfl hbd hi)
      (mem_Ico.mpr ⟨le_rfl,hd⟩)),sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hkb]
  unfold hidden fraction
  rw [he _ hk hm,he _ hd.le le_rfl,Nat.cast_add,Nat.cast_one,← mul_assoc,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hd : (k:ℝ) < d)))]

end Sample
end Saddle.Hard
