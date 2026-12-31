import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Saddle.Distribution

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


variable {A H : ℝ} {n : ℕ}

theorem cutoff_smooth (ha : 0 < A) (hh : 0 < H) : ContDiff ℝ n (cutoff A H) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (A^2) with ht|ht
  · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with y hy
    exact inside ha hh (le_of_lt hy)
  · have hp := lt_of_lt_of_le (by positivity : 0 < A^2) ht
    have hu : ContDiffAt ℝ n (fun x : ℝ ↦ log (x/A^2)/(2*H)) t :=
      ((contDiffAt_id.div_const _).log (by change t/A^2 ≠ 0;positivity)).div_const _
    have hs : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
    apply (contDiffAt_const (c := (1:ℝ)) |>.sub (hs.contDiffAt.comp t hu)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with y hy
    rw [cutoff,if_neg (not_le_of_gt hy)]
    rfl

theorem sm_keep (k : ℕ) : ContDiff ℝ n (keep (d:=d) k) := by
  rw [contDiff_piLp];intro i
  simp only [keep,WithLp.ofLp_toLp]
  split
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  · exact contDiff_const

theorem sm_read (m : ℕ) (u : Perm d) : ContDiff ℝ n (readPart m u) := by
  rw [contDiff_piLp];intro i
  simp only [readPart,WithLp.ofLp_toLp]
  split
  next h => exact (EuclideanSpace.proj (𝕜 := ℝ) (u ⟨i.val,h⟩)).contDiff
  · exact contDiff_const

theorem sm_pair {x y : Pt d → V m} (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) :
    ContDiff ℝ n (fun z ↦ pair (x z) (y z)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (V m) (V m)).symm.contDiff.comp (hx.prodMk hy)

theorem sm_fst : ContDiff ℝ n (fun z : Pt d ↦ z.fst) := (WithLp.fstL 2 ℝ (V d) (V d)).contDiff
theorem sm_snd : ContDiff ℝ n (fun z : Pt d ↦ z.snd) := (WithLp.sndL 2 ℝ (V d) (V d)).contDiff

theorem sm_cut (k : ℕ) : ContDiff ℝ n (cut (d:=d) k) :=
  sm_pair ((sm_keep k).comp sm_fst) ((sm_keep k).comp sm_snd)
theorem sm_readAt (u : World d) : ContDiff ℝ n (readAt m u) :=
  sm_pair ((sm_read m u.1).comp sm_fst) ((sm_read m u.2).comp sm_snd)

theorem sm_mass (k : ℕ) : ContDiff ℝ n (mass (d:=d) k) := by
  unfold mass
  apply ContDiff.sum
  intro i hi
  have hh := (mem_Ico.mp hi).2
  simp only [col,dif_pos hh]
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (⟨i,hh⟩ : Fin d)).contDiff (n:=↑n)
  exact ((h.comp sm_fst).pow 2).add ((h.comp sm_snd).pow 2)

theorem sm_base : ContDiff ℝ n (baseline (d:=d)) :=
  (sm_fst.norm_sq ℝ).sub (sm_snd.norm_sq ℝ)

theorem sm_stage (hη : 0 < η) (hh : 0 < H) {f : Pt d → ℝ} (hf : ContDiff ℝ n f) (j : ℕ) :
    ContDiff ℝ n (stage (cutoff η H) f j) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [stage]
    exact ih.add (((cutoff_smooth hη hh).comp (sm_mass j)).mul
      ((ih.comp (sm_cut _)).sub ih))

theorem sm_embedded (ha : 0 < A) (hh : 0 < H) (hη : 0 < η)
    {f : Pt (m+1) → ℝ} (hf : ContDiff ℝ n f) (u : World d) :
    ContDiff ℝ n (localize A H η f u) :=
  sm_base.add (((cutoff_smooth ha hh).comp (contDiff_id.norm_sq ℝ)).mul
    ((sm_stage hη hh hf m).comp (sm_readAt u)))

end Sample
end Saddle.Hard
