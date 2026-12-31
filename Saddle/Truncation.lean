import Saddle.ProductBound
import Saddle.LocalSaddle

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

structure BlockMap (d e : ℕ) where
  f : Pt d → Pt e
  smooth : ContDiff ℝ (2 : ℕ) f
  line : ∀ (z v : Pt d) (t : ℝ), f (z+t • v) = f z+t • f v
  norm : ∀ z, ‖f z‖ ≤ ‖z‖
  left : ∀ z, z.snd = 0 → (f z).snd = 0
  right : ∀ z, z.fst = 0 → (f z).fst = 0

variable {e : ℕ}
theorem pull_D (P : BlockMap d e) {f : Pt e → ℝ} (hf : C2 f) (z v : Pt d) :
    Ds (f ∘ P.f) z v = Ds f (P.f z) (P.f v) := by
  have he := hess_jet (hf.comp P.smooth) z v
  simp only [Function.comp_apply,P.line] at he
  exact (he.unique (hess_jet hf _ _)).1

theorem pull_H (P : BlockMap d e) {f : Pt e → ℝ} (hf : C2 f) (z u v : Pt d) :
    Hess (f ∘ P.f) z u v = Hess f (P.f z) (P.f u) (P.f v) := by
  have he := test_deriv (hf.comp P.smooth) z u v 0
  have hh := test_deriv hf (P.f z) (P.f u) (P.f v) 0
  simp only [pull_D P hf,P.line,zero_smul,add_zero] at he
  simp only [zero_smul,add_zero] at hh
  exact he.unique hh

theorem keep_add (x y : V d) (t : ℝ) :
    keep k (x+t • y) = keep k x+t • keep k y := by
  apply PiLp.ext;intro i
  simp only [keep,WithLp.ofLp_toLp,PiLp.add_apply,PiLp.smul_apply]
  split <;> simp

theorem keep_zero : keep k (0 : V d) = 0 := by
  apply PiLp.ext;intro i;simp [keep]

theorem cut_line (k : ℕ) (x y : Pt d) (t : ℝ) :
    cut k (x+t • y) = cut k x+t • cut k y :=
  same_pair (keep_add x.fst y.fst t) (keep_add x.snd y.snd t)

theorem cut_sub (k : ℕ) (x y : Pt d) : cut k (x-y) = cut k x - cut k y := by
  simpa only [neg_one_smul,sub_eq_add_neg] using cut_line k x y (-1)

theorem keep_norm (k : ℕ) (x : V d) : ‖keep k x‖^2 ≤ ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [keep,WithLp.ofLp_toLp]
  split
  · exact le_rfl
  · rw [norm_zero];simpa using sq_nonneg ‖x i‖

def proj (k d : ℕ) : BlockMap d d where
  f := cut k
  smooth := sm_cut _
  line := cut_line _
  norm z := by
    rw [WithLp.prod_norm_eq_of_L2,WithLp.prod_norm_eq_of_L2]
    exact sqrt_le_sqrt (add_le_add (keep_norm k z.fst) (keep_norm k z.snd))
  left z h := by change keep k z.snd = 0;rw [h,keep_zero]
  right z h := by change keep k z.fst = 0;rw [h,keep_zero]

def selected (hm : m+1 ≤ d) (u : World d) : BlockMap d (m+1) where
  f := readAt m u
  smooth := sm_readAt _
  line z v t := by
    have h (x y : V d) (σ : Perm d) :
        readPart m σ (x+t • y) = readPart m σ x+t • readPart m σ y := by
      apply PiLp.ext;intro i
      simp only [readPart,WithLp.ofLp_toLp,dif_pos (i.isLt.trans_le hm),PiLp.add_apply,PiLp.smul_apply]
    exact same_pair (h z.fst v.fst u.1) (h z.snd v.snd u.2)
  norm z := by
    rw [WithLp.prod_norm_eq_of_L2,WithLp.prod_norm_eq_of_L2]
    exact sqrt_le_sqrt (add_le_add (read_bound hm u.1 z.fst) (read_bound hm u.2 z.snd))
  left z h := by
    change readPart m u.2 z.snd = 0
    rw [h];apply PiLp.ext;intro i;simp [readPart]
  right z h := by
    change readPart m u.1 z.fst = 0
    rw [h];apply PiLp.ext;intro i;simp [readPart]

theorem swap_cut (i j : ℕ) (z : Pt d) : cut i (cut j z) = cut j (cut i z) := by
  have he (x : V d) : keep i (keep j x) = keep j (keep i x) := by
    apply PiLp.ext;intro l
    simp only [keep,WithLp.ofLp_toLp];split_ifs <;> rfl
  exact same_pair (he z.fst) (he z.snd)

theorem mass_norm (k : ℕ) (z : Pt d) : mass k z = ‖z-cut k z‖^2 := by
  rw [mass,← energy 1,show Ico k d = (range d).filter (fun i ↦ k ≤ i) by ext;simp [and_comm],
    sum_filter]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [col,col,dif_pos h,dif_pos h]
  change (if k ≤ i then z.fst ⟨i,h⟩^2 + z.snd ⟨i,h⟩^2 else 0) =
    (z.fst ⟨i,h⟩ - keep k z.fst ⟨i,h⟩)^2 + (z.snd ⟨i,h⟩ - keep k z.snd ⟨i,h⟩)^2
  simp only [keep,WithLp.ofLp_toLp]
  split_ifs <;> first | omega | simp

theorem tail_norm (k : ℕ) (z : Pt d) : ‖z-cut k z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← mass_norm]
  exact subset_energy _ (fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2) 1 z
end Sample
end Saddle.Hard
