import Saddle.SlideModelLevel
import Saddle.SlideClock

/-!
# Recovering the constants in the unoptimized rate

The two products b and A are the actual product of terminal reciprocal
weights and the actual cumulative loop length, respectively.
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def exposure : List (Pair X) → ℝ → ℝ
  | [], _ => 0
  | p :: ps, b => (p.gain b / 2 + exposure ps (b*w p.T)) / w p.T^2

theorem exposure_nn (ps : List (Pair X)) {b : ℝ} (hb : 0 < b) : 0 ≤ exposure ps b := by
  induction ps generalizing b with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [exposure]
    exact div_nonneg (add_nonneg (half_pos (p.gain_pos hb)).le
      (ih (mul_pos hb (w_pos p.hT)))) (sq_nonneg _)

theorem stored_initial (ps : List (Pair X)) (b : ℝ) (x u : X) :
    stored ps b (fun _ ↦ x) u = exposure ps b * ‖x-u‖^2 := by
  induction ps generalizing b with
  | nil => simp [stored,exposure]
  | cons p ps ih =>
    rw [stored,exposure,ih]
    ring

private theorem price_one (p : Pair X) {i : ℕ} {A b R : ℝ}
    (hb : 0 < b) (h1 : b ≤ A) (h2 : A ≤ 2^(i+1)*b) (hr : 0 ≤ R) :
    (p.L+p.τ+p.M*b)/2 * R / b^2 + b * p.fee ≤
      k5 p.L p.τ p.M p.V p.d R A (i+1) := by
  have ha := hb.trans_le h1
  have hs : (1:ℝ)/(2*b^2) ≤ 2^(2*i+1)/A^2 := by
    have hh := pow_le_pow_left₀ ha.le h2 2
    rw [mul_pow,← pow_mul,show (i+1)*2 = (2*i+1)+1 by omega,pow_succ 2 (2*i+1)] at hh
    field_simp
    linarith only [hh]
  have hm : (1:ℝ)/(2*b) ≤ 2^i/A := by
    rw [pow_succ] at h2
    field_simp
    linarith only [h2]
  have hl := mul_le_mul_of_nonneg_right hs (add_nonneg p.hL p.ht)
  have hc := mul_le_mul_of_nonneg_right hm p.hm
  have hf : 0 ≤ p.fee := add_nonneg p.hd
    (div_nonneg p.hv (mul_nonneg (by norm_num) p.ht))
  have h := add_le_add (mul_le_mul_of_nonneg_right (add_le_add hl hc) hr)
    (mul_le_mul_of_nonneg_right h1 hf)
  unfold k5
  rw [show 2*(i+1)-1 = 2*i+1 by omega,Nat.add_sub_cancel]
  have hd : (p.L+p.τ+p.M*b)/2 * R / b^2 =
      (1 / (2*b^2) * (p.L+p.τ) + 1 / (2*b) * p.M)*R := by field_simp
  rw [hd]
  unfold Pair.fee at *
  convert! h using 1
  ring

theorem price (ps : List (Pair X)) {i : ℕ} {A b R : ℝ}
    (hb : 0 < b) (h1 : b ≤ A) (h2 : A ≤ 2^i*b) (hr : 0 ≤ R) :
    exposure ps b * R / b^2 + b * remaining ps ≤ series i A R ps := by
  induction ps generalizing i b A with
  | nil => simp [exposure,remaining,series]
  | cons p ps ih =>
    have ht := w_pos p.hT
    have hb' := mul_pos hb ht
    have h1' := mul_le_mul h1 (w_bounds p.T).2 ht.le (hb.trans_le h1).le
    have h2' : A * p.T ≤ 2^(i+1)*(b*w p.T) := by
      have hh := mul_le_mul_of_nonneg_left (w_bounds p.T).1 (show 0 ≤ 2^i*b by positivity)
      rw [pow_succ]
      linarith only [hh,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg p.T)]
    have hh := add_le_add (price_one p hb' h1' h2' hr) (ih hb' h1' h2')
    rw [exposure,remaining,series,Pair.gain]
    convert! hh using 1
    field_simp
    ring

end Saddle.Stochastic.Sliding
