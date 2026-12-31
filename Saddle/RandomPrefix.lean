import Saddle.Sampling

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


/-- The same averaging identity holds after restriction to every prefix event. -/
theorem on_prefix {x : World d → Point (V d)} (hx : Known k x) (A : Set (World d))
    (hA : ∀ u v, same k u v → (u ∈ A ↔ v ∈ A))
    (hk : k ≤ m+1) (hm : m+1 ≤ d) (hd : k < d) :
    (∫ u in A, hidden m k u (x u) ∂law d) =
      fraction m d k * ∫ u in A, (∑ i ∈ Ico k d, col u (x u) i) ∂law d := by
  classical
  have ha : MeasurableSet A := Set.Finite.measurableSet (Set.toFinite A)
  have he : Known k (A.indicator x) := by
    intro u v h
    simp only [Set.indicator,hA u v h,hx u v h]
  have hi (s : Finset ℕ) :
      (fun u ↦ ∑ i ∈ s, col u (A.indicator x u) i) =
      A.indicator (fun u ↦ ∑ i ∈ s, col u (x u) i) := by
    funext u
    by_cases h : u ∈ A
    · simp [h]
    · simp [h,col]
  have hb := exact_average he hk hm hd
  unfold hidden at hb ⊢
  rw [hi,hi,integral_indicator ha,integral_indicator ha] at hb
  exact hb

theorem sample {x : World d → Point (V d)} (hx : Known k x) (hR : ∀ u, ‖x u‖ ≤ R)
    (hk : k ≤ m+1) (hm : m+1 ≤ d) (hd : k < d) :
    SampleBound (law d) m d k R (fun u ↦ hidden m k u (x u)) := by
  refine ⟨Integrable.of_finite,Eventually.of_forall (fun u ↦ sum_nonneg fun i _ ↦ col_nn _ _ i),
    ⊥,fun _ ↦ R^2,bot_le,Eventually.of_forall (fun _ ↦ le_rfl),?_⟩
  rw [condExp_bot,exact_average hx hk hm hd]
  have hf : 0 ≤ fraction m d k := by
    have ha : (k:ℝ) ≤ m+1 := by exact_mod_cast hk
    have hb : (k:ℝ) < d := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by linarith)
  refine Eventually.of_forall fun _ ↦ mul_le_mul_of_nonneg_left ?_ hf
  have hu (u) : ∑ i ∈ Ico k d, col u (x u) i ≤ R^2 :=
    (subset_energy _ (fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2) u _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hR u) 2)
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (μ:=law d) Integrable.of_finite (integrable_const (R^2)) hu

def guard (R : ℝ) (z : Point (V d)) := if ‖z‖ ≤ R then z else 0
theorem guard_bound (hR : 0 ≤ R) (z : Point (V d)) : ‖guard R z‖ ≤ R := by
  unfold guard;split
  · assumption
  · rwa [norm_zero]

theorem hidden_add (u : World d) (p z : Point (V d)) :
    hidden m k u p ≤ (4/3)*‖z-p‖^2 + 4*hidden m k u z := by
  have he (a b : ℝ) : a^2 ≤ 4/3*(b-a)^2+4*b^2 := by nlinarith [sq_nonneg (a-4*b)]
  have hs : hidden m k u p ≤ (4/3)*hidden m k u (z-p) + 4*hidden m k u z := by
    rw [hidden,hidden,hidden,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold col;split
    next hi =>
      simp only [show (z-p).fst = z.fst-p.fst from rfl,show (z-p).snd = z.snd-p.snd from rfl,PiLp.sub_apply]
      linarith only [he (p.fst (u.1 ⟨i,hi⟩)) (z.fst (u.1 ⟨i,hi⟩)),
        he (p.snd (u.2 ⟨i,hi⟩)) (z.snd (u.2 ⟨i,hi⟩))]
    · norm_num
  have ht : hidden m k u (z-p) ≤ ‖z-p‖^2 := by
    rw [← energy u,hidden]
    have hi : ∑ i ∈ Ico k (m+1) ∩ range d, col u (z-p) i =
        ∑ i ∈ Ico k (m+1), col u (z-p) i := by
      apply sum_subset inter_subset_left
      intro i hi h
      have hh : ¬ i<d := fun hh ↦ h (mem_inter.mpr ⟨hi,mem_range.mpr hh⟩)
      simp [col,hh]
    rw [← hi]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ ↦ col_nn _ _ i
  linarith only [ht,hs]

theorem miss {u : World d} {z p : Point (V d)}
    (_he : 0 < ε) (hu : ε ≤ 1/2) (hp : ‖p‖ = R)
    (ht : 2*ε^2*R^2 < hidden m k u p)
    (hg : hidden m k u (guard (2*R) z) < (ε/2*(2*R)/4)^2) :
    11/10*(ε*R) < ‖z-p‖ := by
  have hr : 0 ≤ R := hp ▸ norm_nonneg p
  by_contra! h
  have hb : ‖z‖ ≤ 2*R := by
    have hs := norm_sub_norm_le z p
    nlinarith
  rw [guard,if_pos hb] at hg
  have hq := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [ht,hg,hidden_add (m:=m) (k:=k) u p z,hq,sq_nonneg (ε*R)]

end Sample
end Saddle.Hard
