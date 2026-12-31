import Saddle.Existence
import Saddle.Weights

/-! Accounting for the actual thirteen iterates and every recursive shift.
The supplied counter for one invocation of the halving method may depend on its input. -/
noncomputable section
namespace Saddle.Costed
open Saddle.Residual Saddle.Weights Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (C : Fin 3 → E → E) (L : Fin 3 → ℝ) (half : Half E)
  (calls : ℝ → E → Ids → E → ℕ) (a : Fin 3)

/-- One chosen oracle is charged throughout, with a natural-number counter. -/
def spent : ℕ → ℝ → E → Ids → E → ℕ
  | 0, _, _, _, _ => 0
  | k+1, m, β, J, u =>
    if J = ∅ then 0 else
      let S := cut L m J
      let b := (half m β J)^[13] u
      (∑ i ∈ range 13, calls m β J ((half m β J)^[i] u)) +
        (if a ∈ S then 1 else 0) +
        spent k (2*m) (shift C m β S b) (J \ S) b

variable {W H : ℝ} (I : Ids) {w : ℕ → ℝ}

theorem cost_bound (hc : ∀ j β u,
    (calls (2^j) β (active L I j) u : ℝ) ≤ H*w j) (k j : ℕ) (β u : E) :
    (spent C L half calls a k (2^j) β (active L I j) u : ℝ) ≤
    ∑ i ∈ range k, (13 * (H * w (j+i)) + replacement L I a (j+i)) := by
  induction k generalizing j β u with
  | zero => simp [spent]
  | succ k ih =>
    rw [spent]
    split
    · rw [Nat.cast_zero]
      apply sum_nonneg
      intro i _
      have hn := (Nat.cast_nonneg _).trans (hc (j+i) β u)
      exact add_nonneg (mul_nonneg (by norm_num) hn) (by unfold replacement; split <;> norm_num)
    · let J := active L I j
      let m := (2:ℝ)^j
      let S := cut L m J
      let b := (half m β J)^[13] u
      have ht := ih (j+1) (shift C m β S b) b
      rw [active, pow_succ'] at ht
      have hp : (∑ i ∈ range 13, (calls m β J ((half m β J)^[i] u) : ℝ)) ≤
          13 * (H*w j) := by
        simpa using sum_le_sum (s := range 13)
          (fun i _ ↦ hc j β ((half m β J)^[i] u))
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      conv_rhs => rw [sum_range_succ', add_zero, add_comm]
      refine add_le_add (add_le_add hp le_rfl) ?_
      refine ht.trans (le_of_eq (Finset.sum_congr rfl ?_))
      intro i _
      rw [show j+(i+1) = j+1+i by omega]

/-- Joint guarantee for the same trajectory, for one selected component. -/
theorem residual_and_calls [CompleteSpace E] (h : Mono C) (hl : Lip C L)
    (hc : Contracts C half) (hw : Envelope W w) (hW : 1 ≤ W) (hH : 1 ≤ H)
    (bound : ∀ j β u, (calls (2^j) β (active L I j) u : ℝ) ≤ H*w j) (β u : E) :
    let v := solve C L half (fuel L) 1 β I u
    ‖op C 1 β I v‖ ≤ 1 / 16 * ‖v-u‖ ∧
      (spent C L half calls a (fuel L) 1 β I u : ℝ) ≤ 79 * H * W := by
  refine ⟨relative_complete C L half h hl hc β I u, ?_⟩
  have hn := cost_bound C L half calls a I bound (fuel L) 0 β u
  simp only [pow_zero, active, zero_add] at hn
  exact hn.trans (scheduled_cost L I a hw hW hH (fuel L) (fun j ↦ H*w j) (fun _ _ ↦ le_rfl))

end Saddle.Costed
