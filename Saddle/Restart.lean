import Saddle.Budgets
import Saddle.Holder

/-! # Rounded restarts and the deterministic schedule in Section 5 -/
noncomputable section
namespace Saddle.Stochastic
open Real Finset Holder Budgets

structure TermData where
  v : ℝ
  H : ℝ
  V : ℝ
  vn : 0 ≤ v
  vu : v ≤ 1
  hn : 0 ≤ H
  var : 0 ≤ V

def stages (R ε : ℝ) : ℕ := ⌈Real.logb 2 (R / ε)⌉₊
def rad (R : ℝ) (s : ℕ) := R / 2 ^ s
def nScale (p q : TermData) (r : ℝ) := max 1 (max (size p.v p.H r) (size q.v q.H r))
def batch (V n r : ℝ) : ℕ := max 1 ⌈24 * V / (n * r)⌉₊
def term (p : TermData) (r : ℝ) := p.H ^ (2 / (1 + 3 * p.v)) / r ^ theta p.v
def order (p : TermData) (R : ℝ) (S : ℕ) := ∑ s ∈ range S, term p (rad R s)
def work (p q : TermData) (R : ℝ) (S : ℕ) := ∑ s ∈ range S, nScale p q (rad R s)

variable {R ε n r V : ℝ}

theorem rad_pos (hr : 0 < R) (s : ℕ) : 0 < rad R s := by unfold rad; positivity

theorem rad_succ (R : ℝ) (s : ℕ) : rad R (s+1) = rad R s / 2 := by
  rw [rad, rad, pow_succ, div_div]

theorem last_radius (he : 0 < ε) (hr : ε < R) :
    rad R (stages R ε) ≤ ε ∧ ε < 2 * rad R (stages R ε) := by
  have hr' := he.trans hr
  have hp : 0 < R / ε := by positivity
  have h2 : (1:ℝ) < 2 := by norm_num
  have h := (Real.logb_le_iff_le_rpow h2 hp).mp (Nat.le_ceil (Real.logb 2 (R / ε)))
  have ht := Nat.ceil_lt_add_one
    (Real.logb_nonneg h2 ((one_lt_div he).mpr hr).le)
  have ht' := Real.rpow_lt_rpow_of_exponent_lt h2 ht
  rw [Real.rpow_natCast] at h ht'
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_logb
    (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1) hp, Real.rpow_one] at ht'
  unfold stages rad
  rw [div_le_iff₀ (by positivity), ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  rw [div_le_iff₀ he] at h
  rw [div_mul_eq_mul_div, lt_div_iff₀ he] at ht'
  constructor <;> linarith


theorem inv_sum (he : 0 < ε) (hr : ε < R) :
    ∑ s ∈ range (stages R ε), 1 / rad R s < 2 / ε := by
  have hR := he.trans hr
  have aux (k : ℕ) : ∑ s ∈ range k, 1 / rad R s = 1 / rad R k - 1 / R := by
    induction k with
    | zero => simp [rad]
    | succ k ih => rw [sum_range_succ, ih, rad_succ]; ring
  rw [aux]
  have h := (last_radius he hr).2
  exact (sub_lt_self _ (by positivity : 0 < 1 / R)).trans
    ((div_lt_div_iff₀ (rad_pos hR _) he).mpr (by linarith))

theorem restart {e : ℕ → ℝ} (he : 0 < ε) (hr : ε < R) (h0 : e 0 ≤ R)
    (h : ∀ s < stages R ε, e s ≤ rad R s → e (s+1) ≤ rad R s / 2) :
    e (stages R ε) ≤ ε := by
  refine le_trans ?_ (last_radius he hr).1
  generalize stages R ε = k at *
  induction k with
  | zero => simpa [rad] using h0
  | succ k ih =>
    rw [rad_succ]
    exact h k (by omega) (ih (fun s hs ↦ h s (by omega)))

theorem nScale_one (p q : TermData) (r : ℝ) : 1 ≤ nScale p q r := le_max_left _ _

theorem term_nn (p : TermData) (hr : 0 < r) : 0 ≤ term p r :=
  div_nonneg (Real.rpow_nonneg p.hn _) (by positivity)

theorem term_le (p : TermData) (hr : 0 < r) :
    size p.v p.H r ≤ 200 * term p r := by
  obtain ⟨hl,hu⟩ := theta_mem p.vn p.vu
  have hm : 0 ≤ 200 * (1 - p.v) / (1 + p.v) := by
    apply div_nonneg <;> linarith [p.vn,p.vu]
  have h : 200 * (1 - p.v) / (1 + p.v) ≤ 200 :=
    (div_le_iff₀ (by linarith [p.vn])).mpr (by linarith [p.vn])
  have ht := (Real.rpow_le_rpow hm h hl).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 200) hu)
  rw [Real.rpow_one] at ht
  unfold size term
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ht (term_nn p hr)

theorem scale_sum (p q : TermData) (hr : 0 < R) (S : ℕ) :
    work p q R S ≤ S + 200 * (order p R S + order q R S) := by
  unfold work order
  rw [← sum_add_distrib, mul_sum, show (S : ℝ) = ∑ _s ∈ range S, (1:ℝ) by simp,
    ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  have hs := rad_pos hr s
  have hp := term_nn p hs
  have hq := term_nn q hs
  exact max_le (by linarith) (max_le (by linarith [term_le p hs]) (by linarith [term_le q hs]))


theorem batch_bounds (hn : 1 ≤ n) (hr : 0 < r) (hv : 0 ≤ V) :
    0 < batch V n r ∧ V / batch V n r ≤ n * r / 24 ∧
    (steps n : ℝ) * batch V n r ≤ 33 * n + 792 * V * (1 / r) := by
  have hn' : 0 < n := by linarith
  have hb : 1 ≤ batch V n r := le_max_left _ _
  have hb' : (0:ℝ) < batch V n r := Nat.cast_pos.mpr hb
  have hm : 24 * V / (n * r) ≤ (batch V n r : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hu : (batch V n r : ℝ) ≤ 1 + 24 * V / (n * r) := by
    rw [batch, Nat.cast_max, Nat.cast_one]
    exact max_le (le_add_of_nonneg_right (by positivity))
      (by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 24 * V / (n*r))])
  refine ⟨hb,(div_le_iff₀ hb').mpr ?_,?_⟩
  · rw [div_le_iff₀ (by positivity)] at hm
    linarith
  refine (mul_le_mul (step_count hn).2 hu hb'.le (by positivity)).trans_eq ?_
  field_simp
  ring

def samples (p q : TermData) (V R : ℝ) (S : ℕ) :=
  ∑ s ∈ range S, steps (nScale p q (rad R s)) * batch V (nScale p q (rad R s)) (rad R s)

theorem sample_cost (p q : TermData) (he : 0 < ε) (hr : ε < R) (hv : 0 ≤ V) :
    (samples p q V R (stages R ε) : ℝ) ≤ 33 * work p q R (stages R ε) + 1600 * V / ε := by
  unfold samples work
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul]
  refine (sum_le_sum (s := range (stages R ε)) (fun s _ ↦
    (batch_bounds (nScale_one p q _) (rad_pos (he.trans hr) s) hv).2.2)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (inv_sum he hr).le (by positivity : 0 ≤ 792 * V)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) he.le

theorem smooth_work (p q : TermData) (hp : p.v = 1) (hq : q.v = 1) (R : ℝ) (S : ℕ) :
    work p q R S ≤ S * √(max (1 + p.H) (1 + q.H)) := by
  unfold work
  rw [show (S : ℝ) * _ = ∑ _s ∈ range S, √(max (1 + p.H) (1 + q.H)) by simp]
  refine sum_le_sum fun s _ ↦ ?_
  rw [nScale, hp, hq, size_one, size_one]
  have h := le_max_left (1+p.H) (1+q.H)
  have g := le_max_right (1+p.H) (1+q.H)
  exact max_le (Real.one_le_sqrt.mpr (by linarith [p.hn]))
    (max_le (sqrt_le_sqrt (by linarith)) (sqrt_le_sqrt (by linarith)))

end Saddle.Stochastic
