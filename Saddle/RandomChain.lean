import Saddle.LocalSaddle

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


def center (D : Design) := pair D.target D.target
def small (D : Design) (H : ℝ) := D.h D.N / (2*exp H)

theorem one_mass (D : Design) (i : ℕ) (hi : i ≤ D.size) :
    col 1 (center D) i = 2*D.profile i^2 := by
  rw [col,dif_pos (Nat.lt_succ_of_le hi)]
  change D.profile i^2 + D.profile i^2 = _
  ring

theorem suffix (D : Design) (k : ℕ) :
    mass k (center D) = 2*∑ i ∈ Ico k (D.size+1), D.profile i^2 := by
  rw [mass,mul_sum]
  exact sum_congr rfl fun i hi ↦ one_mass D i (Nat.le_of_lt_succ (mem_Ico.mp hi).2)

theorem center_norm (D : Design) :
    ‖center D‖^2 = 2*∑ i ∈ range (D.size+1), D.profile i^2 := by
  simpa only [mass,Nat.Ico_zero_eq_range,energy] using suffix D 0

theorem center_pos (D : Design) : 0 < ‖center D‖ := by
  have hh : 0 < ‖center D‖^2 := by
    rw [center_norm]
    have hn : D.profile 0 = 1 := by simpa [Design.profile] using height_node D.rp D.ρ 0
    exact mul_pos (by norm_num) (sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0,by simp,by rw [hn];norm_num⟩)
  exact lt_of_le_of_ne (norm_nonneg _) (by intro h;rw [← h] at hh;norm_num at hh)

theorem small_ok (D : Design) (H : ℝ) :
    0 < small D H ∧ small D H ^2*exp (2*H) < mass D.size (center D) := by
  have hp : 0 < D.h D.N := pow_pos (sqrt_pos.mpr D.ρp) _
  constructor
  · unfold small;positivity
  rw [suffix,show Ico D.size (D.size+1) = {D.size} by ext; simp,sum_singleton,show D.profile D.size = D.h D.N
    from height_node D.rp _ _,small,two_mul H,exp_add]
  field_simp
  nlinarith [sq_pos_of_pos hp]

theorem center_saddle (D : Design) {θ ψ : ℝ} (hθ : 1 ≤ θ) (hψ : 1 ≤ ψ)
    (hs : 1 ≤ D.n*θ/ψ) (ht : 1 ≤ D.n*ψ/θ) :
    SaddleAt (D.F θ ψ) (center D) := by
  have hg := D.good hθ hψ hs ht
  intro x y
  have hx := (hg.x.model D.target D.target x).1
  have hy := (hg.y.model D.target D.target y).1
  dsimp only at hx hy
  rw [D.exact_grad hθ hψ,inner_zero_left] at hx
  rw [D.exact_grad hψ hθ,inner_zero_left] at hy
  change D.F θ ψ D.target y ≤ _ ∧ _ ≤ D.F θ ψ x D.target
  change D.F θ ψ D.target y ≤ D.F θ ψ D.target D.target ∧
    D.F θ ψ D.target D.target ≤ D.F θ ψ x D.target
  constructor <;> linarith only [hx,hy,sq_nonneg ‖x-D.target‖,sq_nonneg ‖y-D.target‖]

theorem chain_family (D : Design) {θ ψ H A : ℝ} (hθ : 1 ≤ θ) (hψ : 1 ≤ ψ)
    (hfirst : 1 ≤ D.n*θ/ψ) (hsecond : 1 ≤ D.n*ψ/θ)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hN : D.N = blocks D.n ε) (hh : 0 < H) (ha : ‖center D‖ < A) :
    let T := Chain.budget D.n ε D.r
    let J := residual (D.F θ ψ)
    D.n * D.r * log (1/ε) / 8 < (T : ℝ)+1 ∧
    ∃ d : ℕ, D.size+1 ≤ d ∧
      (∀ u : World d, (∀ l : ℕ, ContDiff ℝ l (localize A H (small D H) J u)) ∧
        localSaddle (localize A H (small D H) J u) (plant u (center D))) ∧
      ∀ ask out : History (V d) → Pt d, 99/100 ≤ (law d).real
        {u | 11/10*(ε*‖center D‖) < error A H (small D H) J (center D) T ask out u} := by
  intro T J
  obtain ⟨_,hk,hb,hs⟩ := Chain.hidden_tail D.hn he he' D.rp
  rw [← hN] at hk hs
  have ht : T ≤ D.size := by
    change 2*T ≤ D.size at hk
    omega
  have he'' : 2*ε^2*‖center D‖^2 < mass (2*T) (center D) := by
    rw [center_norm,suffix]
    change 2*ε^2*(∑ i ∈ range (D.size+1), D.profile i^2) <
      ∑ i ∈ Ico (2*T) (D.size+1), D.profile i^2 at hs
    linarith only [hs]
  obtain ⟨hη,hl⟩ := small_ok D H
  have hp := (center_pos D).trans ha
  obtain ⟨d,hd,hf⟩ := finite_family hp hh hη ht he he' J _ (center_pos D) he''
  refine ⟨hb,d,hd,fun u ↦ ⟨fun l ↦ sm_embedded hp hh hη ?_ u,
    local_certificate ha hh hη hd hl (center_saddle D hθ hψ hfirst hsecond) u⟩,hf⟩
  exact (contDiff_const.mul ((D.sm_F θ ψ sm_fst sm_snd).sub contDiff_const)).sub sm_base
end Sample
end Saddle.Hard
