import Saddle.Control

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

variable {f : Pt d → ℝ} {a₁ a₂ α : ℝ}

theorem radial_inner (h : Caps a₁ a₂) (hh : 1 ≤ H) (ha : 0 < η) (j : ℕ) (z v : Pt d) :
    let φ := innerCut (d:=d) η H j
    let r := ‖z-cut j z‖
    |Ds φ z v| * (H*r) ≤ a₁*‖v‖ ∧ |Hess φ z v v| * (H*r^2) ≤ (a₁+a₂)*‖v‖^2 := by
  intro φ r
  have he := hess_jet (smooth_inner ha (by linarith : 0 < H) j) z v
  obtain ⟨s,t,hj,hs,ht⟩ := radial h hh ha (z-cut j z) (v-cut j v)
  have heq : (fun t : ℝ ↦ innerCut η H j (z+t • v)) =
      (fun t : ℝ ↦ cutoff η H (‖z-cut j z+t • (v-cut j v)‖^2)) := by
    funext t
    rw [innerCut,mass_norm,cut_line,smul_sub,add_sub_add_comm]
  rw [heq] at he
  obtain ⟨rfl,rfl⟩ := he.unique hj
  exact ⟨hs.trans (mul_le_mul_of_nonneg_left (tail_norm j v) h.a0),
    ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (tail_norm j v) 2)
      (add_nonneg h.a0 h.b0))⟩

theorem inner_step (hr : Rates M a b c) (h : Caps a₁ a₂) (hh : 1 ≤ H)
    (ha : 0 < η) (hd : 0 ≤ δ) (hu : δ ≤ 1) (hα : 0 ≤ α)
    (hb : (12*a₁+4*a₂)*(M+1) ≤ α*H)
    (hf : Control M a b c δ f) (hs : Flat f) (j : ℕ) :
    Control M a b c (δ+α) (blend f (f ∘ cut (j+1)) (innerCut η H j)) := by
  let g := f ∘ cut (j+1)
  have hg : Control M a b c δ g := hf.pull hr hd (proj (j+1) d)
  have hp := smooth_inner (d:=d) ha (by linarith : 0 < H) j
  apply combine hf hg (hf.sm.add (hp.mul (hg.sm.sub hf.sm)))
  intro z
  refine ⟨innerCut η H j z,(cut_range _ _ _).1,(cut_range _ _ _).2,?_⟩
  have hM : 0 ≤ M+1 := by linarith [hr.m]
  refine blend_close hf.sm hg.sm hp h hh hM hα hb ?_
  intro v
  have hc : cut (j+1) (cut j z) = cut j z := by rw [swap_cut,cut_twice (Nat.le_succ j)]
  have he : g (cut j z) = f (cut j z) := congrArg f hc
  have hd' (u : Pt d) : |Ds g (cut j z) u - Ds f (cut j z) u| ≤ (M+1)*‖z-cut j z‖*‖u‖ := by
    have hu' : Ds g (cut j z) u = Ds f (cut (j+1) (cut j z)) (cut (j+1) u) :=
      pull_D (proj (j+1) d) hf.sm _ _
    rw [hu',hc,flat_D hs (cut_twice le_rfl z),sub_self,abs_zero]
    positivity
  obtain ⟨h1,h2⟩ := radial_inner h hh ha j z v
  refine ⟨_,norm_nonneg _,h1,h2,flat_gap hf.sm hg.sm ?_ ?_ hM z (cut j z) he hd' v⟩
  · intro x u w;exact (hf.glob x u w).trans (by gcongr)
  · intro x u w;exact (hg.glob x u w).trans (by gcongr)

def allowance (m : ℕ) : ℝ := 1/(2*((m:ℝ)+1))
theorem allowance_pos (m : ℕ) : 0 < allowance m := by unfold allowance;positivity
theorem allowance_sum (m : ℕ) : m*allowance m+allowance m = 1/2 := by
  unfold allowance;field_simp

theorem stages {α : ℝ} (hr : Rates M a b c) (h : Caps a₁ a₂) (hh : 1 ≤ H) (ha : 0 < η)
    (hp : 0 < α) (ht : m*α + α ≤ 1) (hb : (12*a₁+4*a₂)*(M+1) ≤ α*H)
    (hf : Control M a b c 0 f) (hs : Flat f) (j : ℕ) (hj : j ≤ m) :
    Control M a b c (j*α) (stage (cutoff η H) f j) := by
  induction j with
  | zero => simpa [stage] using hf
  | succ j ih =>
    have hj' : j ≤ m := by omega
    have hi : (j:ℝ)*α ≤ 1 := by
      have hw : (j:ℝ) ≤ m := by exact_mod_cast hj'
      linarith [mul_le_mul_of_nonneg_right hw hp.le]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact inner_step hr h hh ha (by positivity) hi hp.le hb (ih hj')
      (stage_flat ha (by linarith) hf.sm hs j) j

theorem stage_origin (φ : ℝ → ℝ) (f : Pt d → ℝ) (j : ℕ) : stage φ f j 0 = f 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [stage,cut_zero,ih,sub_self,mul_zero,add_zero]

end Sample
end Saddle.Hard
