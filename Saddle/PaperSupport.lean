import Saddle.PaperBlock
noncomputable section
namespace Saddle.Hard.LocalBlock
open Real Filter Finset Saddle.Chain Saddle.Curvature Saddle.Resisting Saddle.Oracle
open scoped Topology RealInnerProductSpace ContDiff

variable {r : ℕ} {C : ℝ}

theorem origin (M : ℝ) : field M (0 : Space r) 0 = 0 := by
  let z := field M (0 : Space r) 0
  have hp (i : ℕ) : pad (0 : Space r) i = 0 := by simp [pad]
  have hd (i : ℕ) : diff r (pad (0 : Space r)) i = 0 :=
    Design.diff_zero (hp i) (hp (i+1))
  have hs : SpanOK r (pad (0 : Space r)) (pad (0 : Space r)) (pad z) :=
    ⟨fun i _ ↦ by rw [hd,zero_mul],.inr ⟨hp _,hp _,hp _,hp _,fun i _ ↦ hd i⟩⟩
  have hz := B1_hidden hs M
  rw [← representation] at hz
  exact inner_self_eq_zero.mp hz

theorem support (M : ℝ) {k : ℕ} (x y : Space r)
    (hx : x ∈ coordPrefix (r+1) k) (hy : y ∈ coordPrefix (r+1) k) :
    field M x y ∈ coordPrefix (r+1) (k+1) := by
  intro i hi
  let e : Space r := EuclideanSpace.single i 1
  have h (z : Space r) (hz : z ∈ coordPrefix (r+1) k) :
      ∀ j, k ≤ j → pad z j = 0 := by
    intro j hj
    unfold pad;split
    · exact hz _ hj
    · rfl
  have he (j) (hj : j ≤ k) : pad e j = 0 := by
    by_cases hj' : j < r+1
    · have hne : (⟨j,hj'⟩ : Fin (r+1)) ≠ i := by
        intro he; have := congrArg Fin.val he;dsimp at this;omega
      simp only [pad,dif_pos hj',e,EuclideanSpace.single,PiLp.single_apply,if_neg hne]
    · simp [pad,hj']
  have hs : SpanOK r (pad x) (pad y) (pad e) := by
    refine ⟨?_,.inl ⟨he _ (Nat.zero_le _),?_⟩⟩
    · intro j _
      by_cases hj : k ≤ j
      · rw [Design.diff_zero (h x hx _ hj) (h x hx _ (by omega)),zero_mul]
      · rw [Design.diff_zero (he j (by omega)) (he (j+1) (by omega)),mul_zero]
    · rcases le_total r k with hu|hu
      · exact .inl (he _ hu)
      · exact .inr ⟨h x hx _ hu,h y hy _ hu⟩
  have hz := B1_hidden hs M
  rw [← representation] at hz
  simpa [e,EuclideanSpace.inner_single_right] using hz

def ray (r : ℕ) (A : ℝ) : Space r :=
  WithLp.toLp 2 fun i ↦ if i.val = 0 ∨ i.val = r then A else A/(16*√(r:ℝ))

theorem ray_val (A : ℝ) (i : ℕ) (hi : i ≤ r) :
    pad (ray r A) i = if i = 0 ∨ i = r then A else A/(16*√(r:ℝ)) := by
  rw [pad,dif_pos (Nat.lt_succ_of_le hi)]
  rfl

theorem flat_ray (hr : 2 ≤ r) (A : ℝ) (i : ℕ) (hi : i < r) :
    diff r (pad (ray r A)) i = 0 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have he (j : ℕ) (hj : j ≤ r) : scaled r (pad (ray r A)) j = A := by
    unfold scaled
    rw [ray_val _ _ hj]
    split <;> first | rfl | field_simp
  rw [diff,he i hi.le,he (i+1) hi,sub_self,mul_zero]

theorem potential_at (x : Space r) :
    HasGradientAt potential (gradient potential x) x :=
  ((Design.sm_U r (sm_pad (n := 1) contDiff_id)).differentiable (by simp) x).hasGradientAt

theorem slopes (hr : 2 ≤ r) (A : ℝ) (z : Space r) :
    ⟪gradient potential (ray r A),z⟫ = leftSlope A * pad z 0 + slope A * pad z r := by
  have ht := line_derivative (potential_at (r := r)) (ray r A) z 0
  simp only [zero_smul,add_zero,potential,pad_line] at ht
  have hh := ht.unique (U_jet _ _ _).first
  have hd := flat_ray hr A
  have he : diffEnergy r (pad (ray r A)) = 0 :=
    sum_eq_zero fun i hi ↦ by simp [hd i (mem_range.mp hi)]
  have hx : pad (ray r A) 0 = A := by simp [ray_val _ _ (Nat.zero_le _)]
  have hy : pad (ray r A) r = A := by simp [ray_val _ _ le_rfl]
  rw [hh]
  simp only [U1,dot_zero hd,gap1,gap,rad1,radius,hx,hy,he,leftSlope,add_zero]
  ring

end Saddle.Hard.LocalBlock
