import Saddle.Robust

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


def readPart (m : ℕ) (u : Perm d) (x : V d) : V (m+1) :=
  WithLp.toLp 2 fun i ↦ if hi : i.val < d then x (u ⟨i.val,hi⟩) else 0
def readAt (m : ℕ) (u : World d) (z : Pt d) : Pt (m+1) :=
  pair (readPart m u.1 z.fst) (readPart m u.2 z.snd)
def writePart (u : Perm d) (x : V (m+1)) : V d :=
  WithLp.toLp 2 fun i ↦ if hi : (u.symm i).val < m+1 then x ⟨_,hi⟩ else 0
def plant (u : World d) (p : Pt (m+1)) : Pt d :=
  pair (writePart u.1 p.fst) (writePart u.2 p.snd)

theorem read_write (hm : m+1 ≤ d) (u : World d) (p : Pt (m+1)) :
    readAt m u (plant u p) = p := by
  have he (σ : Perm d) (x : V (m+1)) : readPart m σ (writePart σ x) = x := by
    apply PiLp.ext;intro i
    simp only [readPart,writePart,WithLp.ofLp_toLp,dif_pos (i.isLt.trans_le hm),
      Equiv.symm_apply_apply,dif_pos i.isLt]
  exact same_pair (he u.1 p.fst) (he u.2 p.snd)

theorem read_mass (hm : m+1 ≤ d) (u : World d) (z : Pt d) (k : ℕ) :
    mass k (readAt m u z) = hidden m k u z := by
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_Ico.mp hi).2
  rw [col,col,dif_pos hi',dif_pos (hi'.trans_le hm)]
  change (readPart m u.1 z.fst ⟨i,hi'⟩)^2 + (readPart m u.2 z.snd ⟨i,hi'⟩)^2 = _
  simp only [readPart,WithLp.ofLp_toLp,dif_pos (hi'.trans_le hm)]

theorem plant_norm (hm : m+1 ≤ d) (u : World d) (p : Pt (m+1)) :
    ‖plant u p‖ = ‖p‖ := by
  have he : hidden m 0 u (plant u p) = ‖p‖^2 := by
    rw [← read_mass hm,read_write hm,mass,Nat.Ico_zero_eq_range,energy]
  unfold hidden at he
  rw [Nat.Ico_zero_eq_range] at he
  have ht : ∑ i ∈ range (m+1), col u (plant u p) i =
      ∑ i ∈ range d, col u (plant u p) i := by
    refine sum_subset (range_mono hm) ?_
    intro i hi ho
    have hu := mem_range.mp hi
    have ho' := mt mem_range.mpr ho
    rw [col,dif_pos hu]
    change writePart u.1 p.fst (u.1 ⟨i,hu⟩)^2 + writePart u.2 p.snd (u.2 ⟨i,hu⟩)^2 = _
    simp only [writePart,WithLp.ofLp_toLp,Equiv.symm_apply_apply,dif_neg ho'];norm_num
  rw [energy] at ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ht.symm.trans he)

theorem read_known (u v : World d) (hs : same k u v) (z : Pt d) :
    cut k (readAt m u z) = cut k (readAt m v z) := by
  have he (σ τ : Perm d) (x : V d) (hh : ∀ i : Fin d, i.val < k → σ i = τ i) :
      keep k (readPart m σ x) = keep k (readPart m τ x) := by
    apply PiLp.ext;intro i
    simp only [keep,readPart,WithLp.ofLp_toLp]
    split_ifs with h h'
    · rw [hh _ h]
    all_goals rfl
  exact same_pair (he u.1 v.1 z.fst fun i hi ↦ (hs i hi).1)
    (he u.2 v.2 z.snd fun i hi ↦ (hs i hi).2)

theorem target_of_tail {p : Pt (m+1)} (hm : m+1 ≤ d)
    (ht : 2*ε^2*‖p‖^2 < mass (2*T) p) :
    Target m T ‖p‖ ε (fun u : World d ↦ plant u p) := by
  refine ⟨fun u ↦ plant_norm hm u p,fun u ↦ ?_⟩
  rw [← read_mass hm,read_write hm]
  exact ht.trans_le (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) le_rfl)
    (fun _ _ _ ↦ col_nn _ _ _))

theorem hidden_cont (u : World d) : Continuous (hidden m k u) := by
  unfold hidden
  apply continuous_finsetSum
  intro i _
  by_cases hi : i < d
  · simp only [col,dif_pos hi]
    have hx := (EuclideanSpace.proj (𝕜 := ℝ) (u.1 ⟨i,hi⟩)).continuous.comp
      (WithLp.continuous_fst 2 (V d) (V d))
    have hy := (EuclideanSpace.proj (𝕜 := ℝ) (u.2 ⟨i,hi⟩)).continuous.comp
      (WithLp.continuous_snd 2 (V d) (V d))
    exact (hx.pow 2).add (hy.pow 2)
  · simp only [col,dif_neg hi];exact continuous_const
end Sample
end Saddle.Hard
