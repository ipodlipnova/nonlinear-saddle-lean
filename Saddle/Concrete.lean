import Saddle.Lines

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Design
variable (D : Design)

theorem models {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hs : 1 ≤ D.n*u/v) (y : D.Vec) :
    Normalization.Models (fun x ↦ D.F u v x y) (fun x ↦ D.grad u v x y) 1 (D.diag u v) := by
  apply line_models (D.grad_at u v · y)
  intro x z
  have hb := D.second_bounds hu hv hs (D.pad x) (D.pad y) (D.pad z)
  rw [pad_mass] at hb
  simp only [F,pad_line,one_mul]
  exact ⟨_,_,D.objective_jet _ _ _ _ _,hb⟩

theorem grad_mixed {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (x y w : D.Vec) :
    ‖D.grad u v x y - D.grad u v x w‖ ≤ D.mix*‖y-w‖ := by
  let z := D.grad u v x y - D.grad u v x w
  have he := D.mixed hu hv (D.pad x) (D.pad y) (D.pad w) (D.pad z)
  rw [← representation,← representation,← inner_sub_left, D.pad_sub,D.pad_mass,D.pad_mass,
    sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)] at he
  change |⟪z,z⟫| ≤ _ at he
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),sq,← mul_assoc] at he
  rcases (norm_nonneg z).eq_or_lt with h|h
  · have hm : 0 ≤ D.mix := mul_nonneg (mul_nonneg (by norm_num)
      (zero_le_one.trans D.hc.one)) D.np.le
    exact h.ge.trans (mul_nonneg hm (norm_nonneg _))
  · exact le_of_mul_le_mul_right he h

theorem diag_ge {u v : ℝ} (hs : 1 ≤ D.n*u/v) : 1 ≤ D.diag u v := by
  have hr : 1 ≤ (D.r:ℝ) := by exact_mod_cast D.rp
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) D.Mp) hs)
    (one_le_pow₀ hr)

theorem grad_joint {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hs : 1 ≤ D.n*u/v)
    (x y z w : D.Vec) :
    ‖D.grad u v x y - D.grad u v z w‖ ≤ D.diag u v * ‖x-z‖ + D.mix * ‖y-w‖ :=
  (Residual.tri _ (D.grad u v z y) _).trans (add_le_add (models_lip (D.models hu hv hs y)
    zero_le_one (zero_le_one.trans (D.diag_ge hs)) x z) (D.grad_mixed hu hv z y w))

def field (u v : ℝ) (z : Resisting.Point D.Vec) : Resisting.Point D.Vec :=
  WithLp.toLp 2 (D.grad u v z.fst z.snd, D.grad v u z.snd z.fst)
def value (u v : ℝ) (z : Resisting.Point D.Vec) := D.F u v z.fst z.snd

theorem support {k : ℕ} (u v : ℝ) (x y : D.Vec)
    (hx : x ∈ Resisting.coordPrefix (D.size+1) k) (hy : y ∈ Resisting.coordPrefix (D.size+1) k) :
    D.grad u v x y ∈ Resisting.coordPrefix (D.size+1) (k+1) := by
  intro i hi
  let e : D.Vec := EuclideanSpace.single i 1
  have h (z : D.Vec) (hz : z ∈ Resisting.coordPrefix (D.size+1) k) :
      ∀ j, k ≤ j → D.pad z j = 0 := by
    intro j hj
    unfold pad;split
    · exact hz _ hj
    · rfl
  have he (j) (hj : j ≤ k) : D.pad e j = 0 := by
    by_cases hj' : j < D.size+1
    · have hne : (⟨j,hj'⟩ : Fin (D.size+1)) ≠ i := by
        intro he; have := congrArg Fin.val he;dsimp at this;omega
      simp only [pad,dif_pos hj',e,EuclideanSpace.single,PiLp.single_apply,if_neg hne]
    · simp [pad,hj']
  have hz := D.propagate (h x hx) (h y hy) he u v
  rw [← D.representation] at hz
  simpa [e,EuclideanSpace.inner_single_right] using hz

theorem chain (u v : ℝ) (T : ℕ) :
    Resisting.Chain (D.field u v) (Resisting.coordPrefix (D.size+1)) T := by
  intro t _ z hz
  rw [Nat.mul_succ]
  exact ⟨D.support u v _ _ hz.1 hz.2,D.support v u _ _ hz.2 hz.1⟩

theorem diff_congr {r : ℕ} {x y : Seq} (h : ∀ i ≤ r, x i = y i) :
    diffEnergy r x = diffEnergy r y := by
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  simp only [diff,scaled,h i hi'.le,h (i+1) hi']

theorem U_congr {r : ℕ} {x y : Seq} (h : ∀ i ≤ r, x i = y i) : U r x = U r y := by
  simp only [U,gap,radius,diff_congr h,h 0 (Nat.zero_le _),h _ le_rfl]

theorem obj_congr {x y x' y' : Seq} (u v : ℝ) (hx : ∀ i ≤ D.size, x i = x' i)
    (hy : ∀ i ≤ D.size, y i = y' i) : D.obj u v x y = D.obj u v x' y' := by
  have hh {a b : Seq} (h : ∀ i ≤ D.size, a i = b i) (j : ℕ) (hj : j ∈ range D.N) :
      ∀ i ≤ D.r, D.E j a i = D.E j b i := by
    intro i hi
    have hu : D.r*(j+1) ≤ D.size := Nat.mul_le_mul_left _ (mem_range.mp hj)
    have hv := hu
    rw [Nat.mul_succ] at hv
    simp only [E,extract,h _ hu,h (D.r*j+i) (by omega)]
  have hs {a b : Seq} (h : ∀ i ≤ D.size, a i = b i) (l k : ℝ) :
      D.solo l k a = D.solo l k b := by
    unfold solo nodeTerm
    rw [h 0 (by omega)]
    congr 1
    · congr 1
      apply sum_congr rfl
      intro j hj
      rw [h _ (Nat.mul_le_mul_left D.r (Nat.le_of_lt_succ (mem_range.mp hj)))]
    · exact sum_congr rfl (fun j hj ↦ by rw [diff_congr (hh h j hj)])
  unfold obj
  rw [hs hx,hs hy]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hg {a b : Seq} (h : ∀ i ≤ D.size, a i = b i) (l : ℝ) :
      ∀ i ≤ D.r, D.S l j a i = D.S l j b i := by
    intro i hi; simp [S,hh h j hj i hi]
  simp only [block,U_congr (hg hx u),U_congr (hg hy v),endpoint,hg hx u 0 (Nat.zero_le _),
    hg hx u D.r le_rfl,hg hy v 0 (Nat.zero_le _),hg hy v D.r le_rfl]

theorem exact_grad {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    D.grad u v D.target D.target = 0 := by
  let z := D.grad u v D.target D.target
  have ht (i : ℕ) (hi : i ≤ D.size) : D.pad D.target i = D.profile i := by
    rw [pad,dif_pos (Nat.lt_succ_of_le hi)]
    rfl
  have h := (D.objective_jet u v D.profile D.profile (D.pad z)).first
  rw [D.profile_critical hu hv] at h
  have h' := (D.objective_jet u v (D.pad D.target) (D.pad D.target) (D.pad z)).first
  have he := h'.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    D.obj_congr u v (fun i hi ↦ by simp only [line,ht i hi]) ht))
  rw [← representation] at he
  exact inner_self_eq_zero.mp he

end Design
end Saddle.Hard
