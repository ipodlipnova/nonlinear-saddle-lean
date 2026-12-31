import Saddle.Oracle
import Saddle.Existence
import Saddle.Weights

/-! From adaptive halving programs to a single adaptive relative-residual program. -/
noncomputable section
namespace Saddle.Oracle

open Finset Saddle.Residual Saddle.Weights

variable {Ω U E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {O : System Ω U} {K : Bill} {F : Ω → E → E}

def Halves (O : System Ω U) (K : Bill) (F : Ω → E → E) : Prop :=
  ∀ u, Gets O K fun w b ↦ ∀ r, F w r = 0 → ‖b-r‖ ≤ ‖u-r‖ / 2

def Rel (O : System Ω U) (K : Bill) (F : Ω → E → E) : Prop :=
  ∀ u, Gets O K fun w v ↦ ‖F w v‖ ≤ 1/16 * ‖v-u‖

omit [InnerProductSpace ℝ E] in
theorem Halves.repeat (h : Halves O K F) (u : E) (n : ℕ) :
    Gets O (scale n K) fun w b ↦ ∀ r, F w r = 0 → 2^n * ‖b-r‖ ≤ ‖u-r‖ := by
  induction n with
  | zero =>
    have he : scale (↑(0:ℕ)) K = 0 := by ext; simp [scale]
    rw [he]
    exact Gets.pure u fun _ _ _ ↦ by simp
  | succ n ih =>
    have he : scale (↑(n+1:ℕ)) K = scale n K + K := by ext; simp [scale, add_mul]
    rw [he]
    apply ih.bind
    intro b
    apply (h b).post
    intro w v hv hb r hr
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show 2 * ‖v-r‖ ≤ ‖b-r‖ by linarith [hv r hr])
      (by positivity : 0 ≤ (2:ℝ)^n)).trans (hb r hr)

def stage (L : Id → ℝ) (I : Ids) (π : Id → Bill) (B : ℕ → Bill) (j : ℕ) : Bill :=
  scale (↑(13:ℕ)) (B j) + ∑ i ∈ cut L (2^j) (active L I j), π i

theorem range_head (f : ℕ → Bill) (j n : ℕ) :
    ∑ k ∈ range (n+1), f (j+k) = f j + ∑ k ∈ range n, f (j+1+k) := by
  rw [sum_range_succ', add_comm, Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show j + (i+1) = j+1+i by omega]

variable [CompleteSpace E]
variable {C : Ω → Id → E → E} {L : Id → ℝ} {π : Id → Bill} {B : ℕ → Bill} {I : Ids}

theorem certify (hm : ∀ w, Mono (C w)) (hl : ∀ w, Lip (C w) L)
    (read : ∀ i z, Read O (π i) (fun w ↦ C w i z))
    (half : ∀ j β, Halves O (B j) fun w ↦ op (C w) (2^j) β (active L I j))
    (j n : ℕ) (β u : E) (hf : Enough L n (2^j) (active L I j)) :
    Gets O (∑ k ∈ range n, stage L I π B (j+k)) fun w v ↦ ∀ r,
      op (C w) (2^j) β (active L I j) r = 0 →
      Certificate (C w) (2^j) β (active L I j) u r v := by
  induction n generalizing j β u with
  | zero =>
    have he : active L I j = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun a ha ↦ (Nat.lt_irrefl 0) (hf a ha).1
    rw [range_zero, sum_empty]
    simp only [he]
    exact Gets.pure _ fun w r hr ↦ Residual.empty (C w) (hm w) _ (by positivity) β u r hr
  | succ n ih =>
    rw [range_head, stage, add_assoc]
    apply ((half j β).repeat u 13).bind
    intro b
    let S := cut L (2^j) (active L I j)
    have hread : Read O (∑ i ∈ S, π i) (fun w ↦ shift (C w) (2^j) β S b) :=
      (Read.sum S π (fun w i ↦ C w i b) (fun i ↦ read i b)).map (β - (2:ℝ)^j • b + ·)
    apply Gets.bind hread
    intro δ
    have hn : Enough L n (2^(j+1)) (active L I (j+1)) := by
      rw [active, pow_succ']
      exact enough_next L n _ _ hf
    apply (ih (j+1) δ b hn).post
    intro w v hv hδ hb r hr
    subst δ
    rw [active, pow_succ'] at hv
    obtain ⟨r',hr'⟩ := hasRoots (C w) L (hm w) (hl w) (2*2^j) (by positivity)
      (shift (C w) (2^j) β S b) (active L I j \ S)
    apply Residual.step (C w) L (hm w) (hl w) _ (by positivity) β _ u r b r' v hr hr'
    · simpa only [show (2:ℝ)^13 = 8192 by norm_num] using hb r hr
    · exact hv r' hr'

theorem relative_program (hm : ∀ w, Mono (C w)) (hl : ∀ w, Lip (C w) L)
    (read : ∀ i z, Read O (π i) (fun w ↦ C w i z))
    (half : ∀ j β, Halves O (B j) fun w ↦ op (C w) (2^j) β (active L I j))
    (β : E) :
    Rel O (∑ k ∈ range (fuel L), stage L I π B k) (fun w ↦ op (C w) 1 β I) := by
  intro u
  have hf : Enough L (fuel L) (2^0) (active L I 0) := by
    simpa [active] using fuel_enough L I
  have hp := certify hm hl read half 0 _ β u hf
  simp only [zero_add, active, pow_zero] at hp
  apply hp.post
  intro w v hv
  obtain ⟨r, hr⟩ := hasRoots (C w) L (hm w) (hl w) 1 one_pos β I
  obtain ⟨ha, he⟩ := hv r hr
  have ht := tri u v r
  rw [norm_sub_rev u v] at ht
  linarith only [ht, ha, he, norm_nonneg (u-r)]


def quoteBill (H : ℝ) (W : Id → ℝ) (π : Id → Bill) : Bill :=
  fun a ↦ ∑ i, H * W i * π i a

theorem stage_eq (L : Id → ℝ) (I : Ids) (π : Id → Bill) (H : ℝ)
    (w : Id → ℕ → ℝ) (j : ℕ) (a : Id) :
    stage L I π (fun k ↦ quoteBill H (fun i ↦ w i k) π) j a =
      ∑ i, (13 * (H * w i j) + replacement L I i j) * π i a := by
  simp only [stage, scale, quoteBill, Pi.add_apply, Finset.sum_apply, Nat.cast_ofNat,
    add_mul, sum_add_distrib, mul_sum, mul_assoc]
  congr 1
  simp [replacement]

theorem stages_le {H : ℝ} {w : Id → ℕ → ℝ} {W : Id → ℝ} (L : Id → ℝ) (I : Ids)
    (hp : ∀ i, 0 ≤ π i) (hH : 1 ≤ H) (hw : ∀ i, Envelope (W i) (w i))
    (hW : ∀ i, 1 ≤ W i) (n : ℕ) :
    (∑ k ∈ range n, stage L I π (fun j ↦ quoteBill H (fun i ↦ w i j) π) k) ≤
      quoteBill (79*H) W π := by
  intro a
  rw [Finset.sum_apply]
  simp only [stage_eq]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (scheduled_cost L I i (hw i) (hW i) hH n (fun j ↦ H * w i j) (fun _ _ ↦ le_rfl))
    (hp i a)

/-- Each of the three components can itself use any of the original three oracles.
The same program pays every coordinate of the bill, including all shifts. -/
theorem relative_budget {H : ℝ} {w : Id → ℕ → ℝ} {W : Id → ℝ}
    (hm : ∀ x, Mono (C x)) (hl : ∀ x, Lip (C x) L) (hp : ∀ i, 0 ≤ π i)
    (hH : 1 ≤ H) (hw : ∀ i, Envelope (W i) (w i)) (hW : ∀ i, 1 ≤ W i)
    (read : ∀ i z, Read O (π i) (fun x ↦ C x i z))
    (half : ∀ j β, Halves O (quoteBill H (fun i ↦ w i j) π)
      fun x ↦ op (C x) (2^j) β (active L I j)) (β : E) :
    Rel O (quoteBill (79*H) W π) (fun x ↦ op (C x) 1 β I) := by
  intro u
  exact (relative_program hm hl read half β u).weaken (stages_le L I hp hH hw hW _)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem Halves.weaken {D : Bill} (h : Halves O K F) (hk : K ≤ D) : Halves O D F :=
  fun u ↦ (h u).weaken hk

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem Halves.transfer {G : Ω → E → E} (h : Halves O K F)
    (he : ∀ w r, G w r = 0 → F w r = 0) : Halves O K G :=
  fun u ↦ (h u).post fun w _ hx r hr ↦ hx r (he w r hr)

end Saddle.Oracle
