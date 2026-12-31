import Saddle.Budgets
import Saddle.Residual

/-!
# Weights at the regularization levels

The level index may run beyond an oracle's last active level. Its subsequent weights are zero.
We use the rational majorant 5/7 for 1/√2 to obtain a finite bound uniform in the last index.
-/

noncomputable section
namespace Saddle.Weights

open Real Finset Saddle.Budgets

variable {P X Y s t m c W H : ℝ}

/-- The two factors used before removal of the coupling. -/
def left (s c m : ℝ) : ℝ := min s (max 1 (c / m))
def right (s c m : ℝ) : ℝ := max 1 (c / m) / left s c m

theorem factors (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s * t = max 1 c) (hm : 1 ≤ m) :
    1 ≤ left s c m ∧ 1 ≤ right s c m ∧ left s c m * right s c m = max 1 (c / m) ∧
    left s c m ≤ s ∧ right s c m ≤ t := by
  apply split_product hs ht (le_max_left _ _)
  rw [hst]
  have hC : 1 ≤ max 1 c := le_max_left _ _
  refine max_le hC ((div_le_iff₀ (by linarith : 0 < m)).mpr ?_)
  exact (le_max_right 1 c).trans (by
    simpa using mul_le_mul_of_nonneg_left hm (show 0 ≤ max 1 c by linarith))

/-- Scaling a field and freezing any subset of its components cannot increase the rank. -/
theorem rank_mono {s' t' : ℝ} {a b a' b' : Bool} (hs : s' ≤ s) (ht : t' ≤ t)
    (ha : a' = true → a = true) (hb : b' = true → b = true) :
    rank s' t' a' b' ≤ rank s t a b := by
  have hflag {x y : ℝ} (h : x ≤ y) : flag x ≤ flag y := by
    unfold flag
    split_ifs <;> first | decide | linarith
  have hbool {e e' : Bool} (h : e' = true → e = true) : e'.toNat ≤ e.toNat := by
    cases e <;> cases e' <;> simp_all
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hflag hs) (hflag ht)) (hbool ha))
    (hbool hb)

theorem function_level (hm : 1 ≤ m) (hactive : m < P) :
    weight (P / m) * √m ≤ 2 * weight P := by
  have hm0 : 0 < m := by linarith
  have hp : 0 < P := hm0.trans hactive
  unfold weight
  rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), add_mul, div_mul_cancel₀ _ hm0.ne']
  linarith

theorem coupling_level (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s * t = max 1 c) (hm : 1 ≤ m) (hactive : m < max X Y + c) :
    coupling (left s c m) (right s c m) (X / m) (Y / m) * √m ≤ 2 * coupling s t X Y := by
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ √m := Real.one_le_sqrt.mpr hm
  have hm2 : 0 < √m := by linarith
  have hC : 1 ≤ max 1 c := le_max_left _ _
  have hc : c ≤ max 1 c := le_max_right _ _
  have hC0 : 0 ≤ max 1 c := by linarith
  have hD : 0 ≤ max X Y := hX.trans (le_max_left _ _)
  have hlo := (reverse_estimates (Y := Y) hX hs ht hst).1
  have hroot : √m ≤ max 1 c + √(max X Y) := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith only [hactive, hc, Real.sq_sqrt hD, mul_le_mul_of_nonneg_left hC hC0,
      mul_nonneg hC0 (sqrt_nonneg (max X Y))]
  have hratio : c / m * √m ≤ max 1 c := by
    rw [div_mul_eq_mul_div, mul_div_assoc, Real.sqrt_div_self, ← div_eq_mul_inv,
      div_le_iff₀ hm2]
    exact hc.trans (by simpa using mul_le_mul_of_nonneg_left hm1 hC0)
  have hmax : max 1 (c / m) * √m ≤ coupling s t X Y := by
    rw [max_mul_of_nonneg _ _ hm2.le, one_mul]
    exact max_le (hroot.trans hlo)
      ((hratio.trans (le_add_of_nonneg_right (sqrt_nonneg _))).trans hlo)
  obtain ⟨_, _, he, hl, hr⟩ := factors hs ht hst hm
  unfold coupling
  rw [add_mul, add_mul, he, Real.sqrt_div hX, Real.sqrt_div hY,
    mul_assoc (right s c m), mul_assoc (left s c m),
    div_mul_cancel₀ _ hm2.ne', div_mul_cancel₀ _ hm2.ne']
  unfold coupling at hmax
  linarith only [hmax, mul_le_mul_of_nonneg_right hr (sqrt_nonneg X),
    mul_le_mul_of_nonneg_right hl (sqrt_nonneg Y), hst, hC]

/-- An elementary majorant for the inverse square root of the level multiplier. -/
theorem dyadic_bound (j : ℕ) : 1 ≤ √((2 : ℝ) ^ j) * (5 / 7) ^ j := by
  have h : (1 : ℝ) ≤ √2 * (5 / 7) := by
    have hr : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have he : √((2 : ℝ) ^ j) = (√2) ^ j := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, Nat.mul_comm,
      pow_mul, Real.sq_sqrt (by norm_num)]
  rw [he, ← mul_pow]
  exact one_le_pow₀ h

variable {w : ℕ → ℝ}

/-- The first weight is charged once. Later active weights decay with the level multiplier. -/
def Envelope (W : ℝ) (w : ℕ → ℝ) : Prop :=
  w 0 ≤ W ∧ ∀ j : ℕ, 0 < j → w j * √((2 : ℝ) ^ j) ≤ 2 * W

theorem Envelope.tail (h : Envelope W w) (hW : 0 ≤ W) (j : ℕ) (hj : 0 < j) :
    w j ≤ 2 * W * (5 / 7) ^ j := by
  rcases le_total 0 (w j) with hw | hw
  · have hb := mul_le_mul_of_nonneg_left (dyadic_bound j) hw
    have ht := mul_le_mul_of_nonneg_right (h.2 j hj)
      (show 0 ≤ (5 / 7 : ℝ) ^ j by positivity)
    linarith only [hb, ht]
  · exact hw.trans (by positivity)

theorem Envelope.tail_sum (h : Envelope W w) (hW : 0 ≤ W) (n : ℕ) :
    ∑ j ∈ range n, w (j + 1) ≤ 5 * W - 5 * W * (5 / 7) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have ht := h.tail hW (n + 1) (by omega)
    rw [pow_succ] at ht
    linarith only [ih, ht]

theorem Envelope.total (h : Envelope W w) (hW : 0 ≤ W) (n : ℕ) :
    ∑ j ∈ range n, w j ≤ 6 * W := by
  cases n with
  | zero => simp; positivity
  | succ n =>
    rw [sum_range_succ']
    have hp : 0 ≤ 5 * W * (5 / 7) ^ n := by positivity
    linarith only [h.1, h.tail_sum hW n, hp]

/-- Thirteen contractions at each active level and a single replacement evaluation. -/
theorem Envelope.cost (h : Envelope W w) (hW : 1 ≤ W) (hH : 1 ≤ H) (n : ℕ)
    (M : ℕ → ℝ) (hM : ∀ j ∈ range n, M j ≤ H * w j) :
    13 * (∑ j ∈ range n, M j) + 1 ≤ 79 * H * W := by
  have hs : ∑ j ∈ range n, M j ≤ H * (6 * W) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.total (by linarith) n) (by linarith))
    rw [mul_sum]
    exact sum_le_sum hM
  linarith only [hs, one_le_mul_of_one_le_of_one_le hH hW]

/-- At each positive level either the component has been removed or its original
Lipschitz bound is strictly greater than the current multiplier. -/
def Levels (L : ℝ) (price : ℝ → ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → w j = 0 ∨ (2 : ℝ) ^ j < L ∧ w j = price (2 ^ j)

theorem function_envelope (hP : 0 ≤ P) (h₀ : w 0 ≤ weight P)
    (ha : Levels P (fun m ↦ weight (P / m)) w) : Envelope (weight P) w := by
  refine ⟨h₀, ?_⟩
  intro j hj
  rcases ha j hj with h | ⟨hl, hw⟩
  · rw [h, zero_mul]
    linarith [weight_one hP]
  · rw [hw]
    exact function_level (one_le_pow₀ (by norm_num)) hl

theorem coupling_envelope (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s * t = max 1 c) (h₀ : w 0 ≤ coupling s t X Y)
    (ha : Levels (max X Y + c) (fun m ↦ coupling (left s c m) (right s c m)
      (X / m) (Y / m)) w) : Envelope (coupling s t X Y) w := by
  refine ⟨h₀, ?_⟩
  intro j hj
  rcases ha j hj with h | ⟨hl, hw⟩
  · rw [h, zero_mul]
    linarith [coupling_one (X := X) (Y := Y) hs ht]
  · rw [hw]
    exact coupling_level hX hY hs ht hst (one_le_pow₀ (by norm_num)) hl

/-! ## The schedule used by the residual solver -/

open Saddle.Residual

variable (L : Fin 3 → ℝ) (I : Ids) (a : Fin 3)

/-- The active set along the recursion of Residual.solve started at multiplier one.
Extending the schedule past termination leaves the empty set unchanged. -/
def active : ℕ → Ids
  | 0 => I
  | j + 1 => active j \ cut L (2 ^ j) (active j)

theorem active_subset (j : ℕ) : active L I j ⊆ I := by
  induction j with
  | zero => exact Finset.Subset.refl I
  | succ j ih => exact fun _ ha ↦ ih (mem_sdiff.mp ha).1

theorem active_bound {j : ℕ} (hj : 0 < j) (ha : a ∈ active L I j) :
    (2 : ℝ) ^ j < L a := by
  cases j with
  | zero => omega
  | succ j =>
    rw [active] at ha
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp ha
    rw [pow_succ']
    exact lt_of_not_ge fun h ↦ h₂ (mem_filter.mpr ⟨h₁, h⟩)

theorem active_empty {n : ℕ} (h : Enough L n 1 I) : active L I n = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨hn, hu⟩ := h b (active_subset L I n hb)
  linarith [active_bound L I b hn hb]

/-- Charge the weight only on the levels where the component remains active. -/
def charge (price : ℝ → ℝ) (j : ℕ) : ℝ :=
  if a ∈ active L I j then price (2 ^ j) else 0

theorem charge_levels (price : ℝ → ℝ) : Levels (L a) price (charge L I a price) := by
  intro j hj
  unfold charge
  split
  next ha => exact Or.inr ⟨active_bound L I a hj ha, rfl⟩
  next => exact Or.inl rfl

theorem charge_zero (price : ℝ → ℝ) (h : 0 ≤ price 1) : charge L I a price 0 ≤ price 1 := by
  unfold charge
  rw [pow_zero]
  split <;> first | exact le_rfl | exact h

theorem scheduled_function (hP : 0 ≤ L a) :
    Envelope (weight (L a)) (charge L I a (fun m ↦ weight (L a / m))) := by
  have h := charge_zero L I a (fun m ↦ weight (L a / m)) (sqrt_nonneg _)
  rw [div_one] at h
  exact function_envelope hP h (charge_levels L I a _)

theorem scheduled_coupling (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s * t = max 1 c) (hL : L a = max X Y + c) :
    Envelope (coupling s t X Y)
      (charge L I a (fun m ↦ coupling (left s c m) (right s c m) (X / m) (Y / m))) := by
  let price := fun m ↦ coupling (left s c m) (right s c m) (X / m) (Y / m)
  have he : price 1 = coupling s t X Y := by
    have hs0 : 0 < s := by linarith
    have hl : left s c 1 = s := by
      rw [left, div_one, ← hst, min_eq_left]
      simpa using mul_le_mul_of_nonneg_left ht hs0.le
    have hr : right s c 1 = t := by
      rw [right, hl, div_one, ← hst, mul_div_cancel_left₀ _ hs0.ne']
    unfold price
    rw [hl, hr, div_one, div_one]
  have h₀ : 0 ≤ price 1 := he.symm ▸ zero_le_one.trans (coupling_one hs ht)
  have h := charge_levels L I a price
  rw [hL] at h
  exact coupling_envelope hX hY hs ht hst ((charge_zero L I a price h₀).trans_eq he) h

/-- Each paid replacement is accounted for by a decrease in a zero-one activity indicator. -/
def replacement (j : ℕ) : ℝ :=
  if a ∈ cut L (2 ^ j) (active L I j) then 1 else 0

theorem replacement_total (n : ℕ) :
    (∑ j ∈ range n, replacement L I a j) + (if a ∈ active L I n then 1 else 0) =
      if a ∈ I then 1 else 0 := by
  induction n with
  | zero => by_cases ha : a ∈ I <;> simp [active, ha]
  | succ n ih =>
    rw [sum_range_succ, add_assoc, ← ih]
    congr 1
    unfold replacement
    simp only [active, mem_sdiff]
    by_cases h : a ∈ cut L (2 ^ n) (active L I n)
    · have ha := (mem_filter.mp h).1
      simp [ha, h]
    · by_cases ha : a ∈ active L I n <;> simp [h, ha]

/-- Finite cost sum with the exact replacement schedule from Residual.solve. -/
theorem scheduled_cost (h : Envelope W w) (hW : 1 ≤ W) (hH : 1 ≤ H) (n : ℕ)
    (M : ℕ → ℝ) (hM : ∀ j ∈ range n, M j ≤ H * w j) :
    ∑ j ∈ range n, (13 * M j + replacement L I a j) ≤ 79 * H * W := by
  have hr : ∑ j ∈ range n, replacement L I a j ≤ 1 := by
    have ht := replacement_total L I a n
    split_ifs at ht <;> linarith
  rw [sum_add_distrib, ← mul_sum]
  exact (add_le_add_right hr _).trans (h.cost hW hH n M hM)

end Saddle.Weights
