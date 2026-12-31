import Saddle.Interaction

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


abbrev Pt (d : ℕ) := Point (V d)
def keep (k : ℕ) (x : V d) : V d := WithLp.toLp 2 fun i ↦ if i.val < k then x i else 0
def cut (k : ℕ) (z : Pt d) : Pt d := pair (keep k z.fst) (keep k z.snd)
def mass (k : ℕ) (z : Pt d) := ∑ i ∈ Ico k d, col 1 z i

theorem keep_twice {i j : ℕ} (h : i ≤ j) (x : V d) : keep i (keep j x) = keep i x := by
  apply PiLp.ext
  intro l
  change (if l.val < i then if l.val < j then x l else 0 else 0) = _
  by_cases hl : l.val < i
  · simp [keep,hl,hl.trans_le h]
  · simp [keep,hl]

theorem cut_twice {i j : ℕ} (h : i ≤ j) (z : Pt d) : cut i (cut j z) = cut i z :=
  same_pair (keep_twice h z.fst) (keep_twice h z.snd)

theorem mass_cut (j k : ℕ) (z : Pt d) : mass k (cut j z) ≤ mass k z := by
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := (mem_Ico.mp hi).2
  rw [col,col,dif_pos hi',dif_pos hi']
  change (if i < j then z.fst ⟨i,hi'⟩ else 0)^2 + (if i < j then z.snd ⟨i,hi'⟩ else 0)^2 ≤
    z.fst ⟨i,hi'⟩ ^2 + z.snd ⟨i,hi'⟩ ^2
  split
  · exact le_rfl
  · simpa using
      add_nonneg (sq_nonneg (z.fst ⟨i,hi'⟩)) (sq_nonneg (z.snd ⟨i,hi'⟩))

def stage (φ : ℝ → ℝ) (f : Pt d → ℝ) : ℕ → Pt d → ℝ
  | 0 => f
  | j+1 => fun z ↦ stage φ f j z + φ (mass j z)*(stage φ f j (cut (j+1) z) - stage φ f j z)

/-- The entire truncation sequence preserves every earlier exact local identity. -/
theorem local_tail {φ : ℝ → ℝ} (hφ : ∀ t, t < η^2 → φ t = 1)
    (f : Pt d → ℝ) {j : ℕ} (hk : k < j) (z : Pt d) (hz : mass k z < η^2) :
    stage φ f j z = stage φ f j (cut (k+1) z) := by
  induction j generalizing z with
  | zero => omega
  | succ j ih =>
    simp only [stage]
    have hm := (mass_cut (k+1) k z).trans_lt hz
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with he|hl
    · subst j
      rw [hφ _ hz,hφ _ hm,cut_twice le_rfl];ring
    · have h1 := ih hl z hz
      have h2 := ih hl (cut (j+1) z) ((mass_cut (j+1) k z).trans_lt hz)
      rw [cut_twice (Nat.succ_le_succ hl.le)] at h2
      have hh : cut (j+1) (cut (k+1) z) = cut (k+1) z := by
        have h (x : V d) : keep (j+1) (keep (k+1) x) = keep (k+1) x := by
          apply PiLp.ext;intro l
          change (if l.val < j+1 then if l.val < k+1 then x l else 0 else 0) =
            (if l.val < k+1 then x l else 0)
          split_ifs <;> first | rfl | omega
        exact same_pair (h z.fst) (h z.snd)
      rw [h1,h2,hh];ring

/-- A logarithmic cutoff as a function of the *squared* radius. -/
def cutoff (a H t : ℝ) :=
  if t ≤ 0 then (1:ℝ) else 1 - Real.smoothTransition (log (t/a^2)/(2*H))

theorem inside {a H t : ℝ} (ha : 0 < a) (hh : 0 < H) (ht : t ≤ a^2) :
    cutoff a H t = 1 := by
  unfold cutoff;split
  · rfl
  next hp =>
    have := lt_of_not_ge hp
    have hu := Real.log_nonpos (by positivity : 0 ≤ t/a^2) ((div_le_one (by positivity)).mpr ht)
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu (by positivity)),
      sub_zero]

theorem outside {a H t : ℝ} (ha : 0 < a) (hh : 0 < H) (ht : a^2*exp (2*H) ≤ t) :
    cutoff a H t = 0 := by
  have hp := lt_of_lt_of_le (by positivity : 0 < a^2 * exp (2*H)) ht
  have hu : exp (2*H) ≤ t/a^2 := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  rw [cutoff,if_neg (not_le_of_gt hp),Real.smoothTransition.one_of_one_le
    ((one_le_div (by positivity)).mpr ((le_log_iff_exp_le (by positivity)).mpr hu)),sub_self]

theorem unchanged {a H : ℝ} (ha : 0 < a) (hh : 0 < H) (f : Pt d → ℝ)
    (j : ℕ) (z : Pt d) (hz : a^2*exp (2*H) ≤ mass j z) :
    stage (cutoff a H) f j z = f z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have ht : a^2*exp (2*H) ≤ mass j z := hz.trans (sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico (Nat.le_succ _) le_rfl) fun _ _ _ ↦ col_nn _ _ _)
    simp only [stage]
    rw [outside ha hh ht,zero_mul,add_zero,ih ht]
end Sample
end Saddle.Hard
