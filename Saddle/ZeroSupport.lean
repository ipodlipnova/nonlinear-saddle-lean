import Saddle.Truncation

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

def Flat (f : Pt d → ℝ) :=
  ∀ (k : ℕ) (z v : Pt d), cut k z = z → cut (k+1) v = 0 → Ds f z v = 0

def innerCut (η H : ℝ) (j : ℕ) (z : Pt d) := cutoff η H (mass j z)
theorem smooth_inner (ha : 0 < η) (hh : 0 < H) (j : ℕ) :
    C2 (innerCut (d:=d) η H j) := (cutoff_smooth ha hh).comp (sm_mass j)

theorem cut_zero (k : ℕ) : cut k (0 : Pt d) = 0 := same_pair keep_zero keep_zero

theorem col_even {z v : Pt d} (hz : cut k z = z) (hv : cut (k+1) v = 0)
    (t : ℝ) (i : ℕ) : col 1 (z+t • v) i = col 1 (z+(-t) • v) i := by
  by_cases hi : i < d
  · rw [col,col,dif_pos hi,dif_pos hi]
    let l : Fin d := ⟨i,hi⟩
    change (z.fst l + t*v.fst l)^2 + (z.snd l+t*v.snd l)^2 =
      (z.fst l + -t*v.fst l)^2 + (z.snd l+ -t*v.snd l)^2
    by_cases h : i < k
    · have h' : i < k+1 := by omega
      have hx := congrArg (fun w : Pt d ↦ w.fst l) hv
      have hy := congrArg (fun w : Pt d ↦ w.snd l) hv
      change (if i < k+1 then v.fst l else 0) = 0 at hx
      change (if i < k+1 then v.snd l else 0) = 0 at hy
      rw [if_pos h'] at hx hy
      rw [hx,hy];ring
    · have hx := congrArg (fun w : Pt d ↦ w.fst l) hz.symm
      have hy := congrArg (fun w : Pt d ↦ w.snd l) hz.symm
      change z.fst l = (if i < k then z.fst l else 0) at hx
      change z.snd l = (if i < k then z.snd l else 0) at hy
      rw [if_neg h] at hx hy
      rw [hx,hy];ring
  · simp [col,hi]

theorem even_zero (hf : C2 F) (z v : E)
    (h : ∀ t : ℝ, F (z+t • v) = F (z+(-t) • v)) : Ds F z v = 0 := by
  have he := (hess_jet hf z v).first
  have he' : HasDerivAt (fun t : ℝ ↦ F (z+t • v)) (Ds F z v) (-(0:ℝ)) := by rwa [neg_zero]
  have hh := he'.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hs : (fun t : ℝ ↦ F (z+t • v)) ∘ (fun t ↦ -t) =
      fun t : ℝ ↦ F (z+t • v) := funext (fun t ↦ (h t).symm)
  change HasDerivAt ((fun t : ℝ ↦ F (z+t • v)) ∘ (fun t ↦ -t)) (Ds F z v * -1) 0 at hh
  rw [hs] at hh
  linarith only [he.unique hh]

theorem inner_flat (ha : 0 < η) (hh : 0 < H) (j : ℕ) :
    Flat (innerCut (d:=d) η H j) := by
  intro k z v hz hv
  apply even_zero (smooth_inner ha hh j)
  intro t
  unfold innerCut mass
  rw [sum_congr rfl fun i _ ↦ col_even hz hv t i]

variable {f g : Pt d → ℝ}
theorem projected_flat (hf : C2 f) (h : Flat f) (j : ℕ) : Flat (f ∘ cut j) := by
  intro k z v hz hv
  rw [show Ds (f ∘ cut j) z v = _ from pull_D (proj j d) hf z v]
  exact h k _ _ (by change cut k (cut j z) = _;rw [swap_cut,hz];rfl)
    (by change cut (k+1) (cut j v) = _;rw [swap_cut,hv,cut_zero])

theorem stage_flat (ha : 0 < η) (hh : 0 < H) (hf : C2 f) (h : Flat f) (j : ℕ) :
    Flat (stage (cutoff η H) f j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    let g := stage (cutoff η H) f j
    have hg : C2 g := sm_stage ha hh hf j
    let φ := innerCut (d:=d) η H j
    have hp : C2 φ := smooth_inner ha hh j
    intro k z v hz hv
    have hj := (hess_jet (sm_stage ha hh hf (j+1)) z v).first.unique
      ((hess_jet hg z v).add ((hess_jet hp z v).mul
       ((hess_jet (hg.comp (sm_cut (j+1))) z v).sub (hess_jet hg z v)))).first
    have he : Ds g z v = 0 := ih k z v hz hv
    have he' : Ds φ z v = 0 := inner_flat ha hh j k z v hz hv
    rw [hj,he,he',projected_flat hg ih (j+1) k z v hz hv];ring

theorem flat_D (h : Flat f) {z : Pt d} (hz : cut k z = z) (v : Pt d) :
    Ds f z (cut (k+1) v) = Ds f z v := by
  have he := h k z (v-cut (k+1) v) hz (by rw [cut_sub,cut_twice le_rfl,sub_self])
  rw [Ds,map_sub,sub_eq_zero] at he
  exact he.symm

end Sample
end Saddle.Hard
