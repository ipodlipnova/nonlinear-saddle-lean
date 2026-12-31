import Saddle.Metric

/-! A common componentwise allowance per step, despite varying inner parameters. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Real
variable {K D R : Bill} {P Q M N c A B n s t s' t' i H W : ℝ} {a b e f : Bool} {d : ℕ}

theorem budget_mono (hk : 0 ≤ K) (hd : 0 ≤ D) (hr : 0 ≤ R) (hw : 0 ≤ W)
    (P Q : ℝ) {h l : ℝ} (hh : h ≤ l) : budget h P Q W K D R ≤ budget l P Q W K D R := by
  intro j
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)) (hk j))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _)) (hd j)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hw) (hr j))

def pre (e f : Bool) (K D : Bill) := gate (!e) K + gate (!f) D
def post (e f : Bool) (K D R : Bill) := gate e K + gate f D + R

theorem gate_split (e : Bool) (K : Bill) (j : Id) :
    gate (!e) K j + gate e K j = K j := by cases e <;> simp [gate]

theorem allocate_one (hH : 1 ≤ H) (hn : 1 ≤ n) (hk : 0 ≤ K) (hw : n ≤ W)
    {w : ℝ} (hw' : n*w ≤ 5*W) (j : Id) :
    K j + 79*H*w*K j ≤ 400*H/n*W*K j := by
  have hn' : 0 < n := by linarith
  have h : 1 + 79*H*w ≤ 400*H/n*W := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn']
    have h1 := mul_le_mul_of_nonneg_left hw' (show 0 ≤ H by linarith)
    have h2 := le_mul_of_one_le_left (show 0 ≤ W by linarith) hH
    linarith
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (show 0 ≤ K j from hk j)

theorem allocate_term (hH : 1 ≤ H) (hn : 1 ≤ n) (hk : 0 ≤ K) (hp : 0 ≤ P)
    (ha : Valid a P K) (hw : a = true → n ≤ weight P) {P' : ℝ}
    (hp' : P' ≤ 2*P/(64*n^2)) (e : Bool) (j : Id) :
    gate (!e) K j + 79*H*weight (gate e P')*gate e K j + gate e K j ≤
      400*H/n*weight P*K j := by
  by_cases ha' : a = false
  · rw [(ha ha').2]
    cases e <;> simp [gate]
  have hw' := hw (by simpa using ha')
  cases e
  · simp [gate]
    have h := allocate_one hH hn hk hw' (w := 0) (by linarith [weight_one hp]) j
    simpa using h
  · simp only [gate, Bool.not_true, Bool.false_eq_true, if_false, if_true, Pi.zero_apply, zero_add]
    rw [add_comm]
    exact allocate_one hH hn hk hw' (function_cost hn hp hw' hp').2 j

def innerBill (d : ℕ) (A B i : ℝ) (e f : Bool) (s' t' P Q M N : ℝ) (K D R : Bill) :=
  budget (79*factor d) (gate e ((i/A * kx A B)^2*P)) (gate f (ky B^2*Q))
    (coupling s' t' (kx A B^2*(1+M)) (ky B^2*(1+N))) (gate e K) (gate f D) R

theorem metric_scales (hA : 0 < A) (hn : 1 ≤ n) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hm : 0 ≤ M) (hc : 0 ≤ c) (hu : A ≤ 9 * (64*n^2)) (hi : (i/A)^2*A ≤ 2)
    (hB : B = 64*n^2) :
    (i/A * kx A B)^2*P ≤ 2*P/(64*n^2) ∧ ky B^2*Q ≤ 2*Q/(64*n^2) ∧
    kx A B^2*(1+M) ≤ 9*(1+M) ∧ kx A B*ky B*c ≤ c/n := by
  subst B
  have hb : 0 < 64*n^2 := mul_pos (by norm_num) (pow_pos (by linarith) _)
  rw [mul_pow, kx2 hA hb, ky2 hb, kxy hA hb,
    show (i/A)^2*(A/(64*n^2))*P = (i/A)^2*A*P/(64*n^2) by ring,
    ← div_eq_inv_mul, div_mul_eq_mul_div]
  exact scales hn hp hq hm hc hu hi

theorem allocate (hk : 0 ≤ K) (hd : 0 ≤ D) (hr : 0 ≤ R)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hm : 0 ≤ M) (hN : 0 ≤ N)
    (ha : Valid a P K) (hb : Valid b Q D) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hn : n = stepSize t P Q a b) (hB : B = 64*n^2)
    (hl : 1 ≤ s') (hu : 1 ≤ t') (hls : s' ≤ s) (hut : t' ≤ t/n)
    (hx : (i/A*kx A B)^2*P ≤ 2*P/(64*n^2)) (hy : ky B^2*Q ≤ 2*Q/(64*n^2))
    (hM : kx A B^2*(1+M) ≤ 9*(1+M)) (d : ℕ) (e f : Bool) :
    pre e f K D + (innerBill d A B i e f s' t' P Q M N K D R + post e f K D R) ≤
    budget (400*factor d/n) P Q (coupling s t M N) K D R := by
  obtain ⟨hn1,hnt,hnp,hnq⟩ := step_bounds ht hp hq a b
  rw [← hn] at hn1 hnt hnp hnq
  have hnW : n ≤ coupling s t M N := by
    unfold coupling
    have hst := le_mul_of_one_le_left (show 0 ≤ t by linarith) hs
    linarith only [hnt,hst, mul_nonneg (show 0 ≤ t by linarith) (sqrt_nonneg M),
      mul_nonneg (show 0 ≤ s by linarith) (sqrt_nonneg N)]
  have he : ky B^2*(1+N) = (1+N)/(64*n^2) := by
    subst B
    rw [ky2 (mul_pos (by norm_num) (pow_pos (by linarith) _)), div_eq_inv_mul]
  have hw := (coupling_cost hs ht hn1 hl hu hls hut hm hN hM).2
  rw [← he] at hw
  intro j
  have h1 := allocate_term (factor_one d) hn1 hk hp ha hnp hx e j
  have h2 := allocate_term (factor_one d) hn1 hd hq hb hnq hy f j
  have h3 := allocate_one (factor_one d) hn1 hr hnW hw j
  simp only [budget, scale, pre, post, innerBill, Pi.add_apply]
  linarith only [h1,h2,h3]

theorem total_budget (hk : 0 ≤ K) (hd : 0 ≤ D) (hr : 0 ≤ R) (hw : 0 ≤ W)
    (hn : 1 ≤ n) (P Q : ℝ) (d : ℕ) :
    scale (steps n) (budget (400*factor d/n) P Q W K D R) ≤ budget (factor (d+1)) P Q W K D R := by
  have h : (steps n : ℝ) * (400*factor d/n) ≤ factor (d+1) := by
    rw [factor_succ]
    have h' : 0 < n := by linarith
    have hd' : 0 ≤ factor d := by linarith [factor_one d]
    apply (mul_le_mul_of_nonneg_right (step_count hn).2 (by positivity : 0 ≤ 400*factor d/n)).trans
    exact le_of_eq (by field_simp; ring)
  apply le_trans _ (budget_mono hk hd hr hw P Q h)
  exact le_of_eq (by ext; simp [scale,budget]; ring)

end Saddle.Oracle
