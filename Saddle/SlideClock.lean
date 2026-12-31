import Saddle.SlidePair

/-!
# Recursive sliding weights, accumulated curvature and warm-start potential

Here w (j+1) is the reciprocal of the averaging coefficient at iteration j,
and b is the product of the terminal reciprocal coefficients of the ancestors.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def w : ℕ → ℝ
  | 0 => 0
  | i+1 => (1 + Real.sqrt (1 + 4*(w i)^2))/2

theorem w_bounds (i : ℕ) : (i : ℝ)/2 ≤ w i ∧ w i ≤ (i : ℝ) := by
  induction i with
  | zero => simp [w]
  | succ i ih =>
    rw [w, Nat.cast_succ]
    have hn : 0 ≤ w i := by linarith [ih.1, Nat.cast_nonneg (α := ℝ) i]
    have h1 : 2 * w i ≤ Real.sqrt (1 + 4*(w i)^2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have h2 : Real.sqrt (1 + 4*(w i)^2) ≤ 1 + 2*w i := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> nlinarith
    constructor <;> linarith

theorem w_pos {i : ℕ} (hi : 0 < i) : 0 < w i :=
  lt_of_lt_of_le (by positivity) (w_bounds i).1

theorem w_one (i : ℕ) : 1 ≤ w (i+1) := by
  rw [w]
  have h := Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ 1 + 4*(w i)^2 by nlinarith)
  linarith

theorem w_mono : Monotone w := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [w]
  have h := Real.le_sqrt_of_sq_le (show (2*w i)^2 ≤ 1 + 4*(w i)^2 by nlinarith)
  linarith

def alpha (i : ℕ) := (w (i+1))⁻¹

theorem alpha_pos (i : ℕ) : 0 < alpha i := inv_pos.mpr (w_pos (by omega))
theorem alpha_le (i : ℕ) : alpha i ≤ 1 := inv_le_one_of_one_le₀ (w_one i)

theorem weight_diff (i : ℕ) : w (i+1)^2 - w (i+1) = w i^2 := by
  rw [w]
  nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + 4*(w i)^2 by positivity)]

def Pair.gain (p : Pair X) (b : ℝ) := p.L + p.τ + p.M * (b * w p.T)
def Pair.fee (p : Pair X) := p.d + p.V / (2 * p.τ)
def Pair.share (p : Pair X) (i : ℕ) := w i ^ 2 / w p.T ^ 2

theorem Pair.gain_pos (p : Pair X) {b : ℝ} (hb : 0 < b) : 0 < p.gain b := by
  unfold gain
  have ht := w_pos p.hT
  rcases p.hm.eq_or_lt with he|he
  · rw [← he, zero_mul, add_zero]
    linarith [p.active]
  · exact add_pos_of_nonneg_of_pos (add_nonneg p.hL p.ht) (by positivity)

theorem Pair.curvature (p : Pair X) {r b : ℝ} (hb : 1 ≤ r*b) {i : ℕ} (hi : i < p.T) :
    r*alpha i*(p.L+p.τ) + p.M ≤ r*alpha i*p.gain b ∧
    1 ≤ (r*alpha i)*(b*w p.T) := by
  have hc : 1 ≤ alpha i * w p.T := by
    unfold alpha
    rw [inv_mul_eq_div]
    exact (one_le_div (w_pos (by omega))).mpr (w_mono hi)
  have hn : 1 ≤ r*alpha i*(b*w p.T) := by
    convert! one_le_mul_of_one_le_of_one_le hb hc using 1
    ring
  refine ⟨?_,hn⟩
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left hn p.hm]

theorem Pair.share_step (p : Pair X) (i : ℕ) :
    p.share (i+1) * (1 - alpha i) = p.share i := by
  have ht := w_pos p.hT
  have hi := w_pos (Nat.succ_pos i)
  unfold share alpha
  rw [← weight_diff i]
  field_simp

theorem Pair.share_scale (p : Pair X) (i : ℕ) :
    p.share (i+1) * alpha i ^ 2 = 1 / w p.T ^ 2 := by
  have ht := w_pos p.hT
  have hi := w_pos (Nat.succ_pos i)
  unfold share alpha
  field_simp

theorem Pair.share_one (p : Pair X) : p.share p.T = 1 :=
  div_self (pow_ne_zero _ (w_pos p.hT).ne')

def remaining : List (Pair X) → ℝ
  | [] => 0
  | p :: ps => w p.T * (p.fee + remaining ps)

theorem remaining_nn (ps : List (Pair X)) : 0 ≤ remaining ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact mul_nonneg (w_pos p.hT).le
      (add_nonneg (add_nonneg p.hd (div_nonneg p.hv (mul_nonneg (by norm_num) p.ht))) ih)

theorem Pair.share_fee (p : Pair X) (ps : List (Pair X)) {i : ℕ} (hi : i < p.T) :
    p.share i * remaining (p::ps) + p.share (i+1) * (p.fee + remaining ps) ≤
      p.share (i+1) * remaining (p::ps) := by
  have hh : 1 ≤ alpha i * w p.T := by
    unfold alpha
    rw [inv_mul_eq_div]
    exact (one_le_div (w_pos (by omega))).mpr (w_mono hi)
  have hf : 0 ≤ p.fee + remaining ps := add_nonneg
    (add_nonneg p.hd (div_nonneg p.hv (mul_nonneg (by norm_num) p.ht))) (remaining_nn ps)
  have hn : 0 ≤ p.share (i+1) := by unfold share; positivity
  rw [← p.share_step, remaining]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hn hf)]

def stored : List (Pair X) → ℝ → (ℕ → X) → X → ℝ
  | [], _, _, _ => 0
  | p :: ps,b,z,u =>
    (p.gain b / 2 * ‖z 0-u‖^2 + stored ps (b*w p.T) (fun i ↦ z (i+1)) u) / w p.T^2

theorem stored_nn (ps : List (Pair X)) {b : ℝ} (hb : 0 < b) (z : ℕ → X) (u : X) :
    0 ≤ stored ps b z u := by
  induction ps generalizing b z with
  | nil => exact le_rfl
  | cons p ps ih =>
    have hh := ih (mul_pos hb (w_pos p.hT)) (fun i ↦ z (i+1))
    have hg := p.gain_pos hb
    rw [stored]
    positivity

end Saddle.Stochastic.Sliding
