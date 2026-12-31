import Saddle.SlidingBudgetOrder

/-! # The rates and the residual example at the end of Section 5 -/
noncomputable section
namespace Saddle.Stochastic
open Real Budgets Holder Finset

/-- Smooth specialization of the two-level coupling bound. -/
theorem smooth_coupling (p q : TermData) (hp : p.v = 1) (hq : q.v = 1)
    (R : ℝ) (S : ℕ) {M N : ℝ} (c : ℝ) :
    work p q R S * √(1 + min M N) + S * target M N c ≤
      S * (target M N c + √(max (1+p.H) (1+q.H) * (1 + min M N))) := by
  have hh : 0 ≤ max (1+p.H) (1+q.H) :=
    le_trans (by linarith [p.hn] : 0 ≤ 1+p.H) (le_max_left _ _)
  rw [Real.sqrt_mul hh]
  linarith only [mul_le_mul_of_nonneg_right (smooth_work p q hp hq R S)
    (Real.sqrt_nonneg (1+min M N))]

theorem smooth_separation (p q : TermData) (hp : p.v = 1) (hq : q.v = 1)
    (R : ℝ) (S : ℕ) {M N c : ℝ} (hc : 0 ≤ c)
    (h : max (1+p.H) (1+q.H) * (1 + min M N) ≤ (target M N c)^2) :
    work p q R S * √(1 + min M N) + S * target M N c ≤ 2 * S * target M N c := by
  have ht : 0 ≤ target M N c := by unfold target; positivity
  have he := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq ht] at he
  linarith only [smooth_coupling p q hp hq R S (M := M) (N := N) c,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg S)]

theorem balanced_example {D : ℝ} (hd : 1 ≤ D) :
    D ^ ((3:ℝ)/4) ≤ target D D (√D) ∧ target D D (√D) ≤ 4 * D ^ ((3:ℝ)/4) ∧
    D ≤ √(D * (1+D)) ∧ √(D * (1+D)) ≤ 2 * D := by
  have hd0 : 0 ≤ D := by linarith
  have h : √(√D * √(D*D)) = D ^ ((3:ℝ)/4) := by
    rw [Real.sqrt_mul_self hd0, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_add_one (by linarith : D ≠ 0), ← Real.rpow_mul hd0]
    norm_num
  have hs : √D ≤ D ^ ((3:ℝ)/4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have ht := Real.one_le_rpow hd (by norm_num : (0:ℝ) ≤ 3/4)
  rw [target,max_self,h]
  refine ⟨by linarith [sqrt_nonneg D],by linarith,?_,?_⟩
  · exact (Real.le_sqrt hd0 (by positivity)).mpr (by nlinarith)
  · rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩

/-- A lower estimate on the actual outer schedule for a nonsmooth remainder.
The last restart alone costs a positive multiple of ε^(-θ). -/
theorem holder_growth (p q : TermData) (hp : p.v < 1) (hh : 0 < p.H)
    {R ε : ℝ} (he : 0 < ε) (hr : ε < R) :
    let a := (200 * (1 - p.v) / (1 + p.v)) ^ theta p.v * p.H ^ (2 / (1 + 3 * p.v))
    0 < theta p.v ∧ 0 < a ∧ a / (2 * ε) ^ theta p.v ≤ work p q R (stages R ε) := by
  intro a
  have hv := p.vn
  have ht : 0 < theta p.v := div_pos (by linarith) (by positivity)
  have h1 : 0 < 1 - p.v := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hb := (last_radius he hr).1
  refine ⟨ht,ha,?_⟩
  cases h : stages R ε with
  | zero => rw [h,rad,pow_zero,div_one] at hb; linarith
  | succ s =>
    rw [h,rad_succ] at hb
    have hu := Real.rpow_le_rpow (rad_pos (he.trans hr) s).le
      (show rad R s ≤ 2 * ε by linarith) ht.le
    have hpos := rad_pos (he.trans hr) s
    have hc : a / (2 * ε) ^ theta p.v ≤ size p.v p.H (rad R s) :=
      div_le_div_of_nonneg_left ha.le (by positivity) hu
    refine hc.trans ((show size p.v p.H (rad R s) ≤ nScale p q (rad R s) from le_max_of_le_right (le_max_left _ _)).trans ?_)
    exact single_le_sum (f := fun i ↦ nScale p q (rad R i))
      (fun i _ ↦ zero_le_one.trans (nScale_one _ _ _)) (mem_range.mpr (Nat.lt_succ_self _))

def scalarResidual (v t : ℝ) := t + (if t > 0 then (1:ℝ) else if t < 0 then -1 else 0) * |t| ^ v

/-- Unbounded residual-to-distance ratio in every punctured neighbourhood. -/
theorem residual_unbounded {v : ℝ} (hv : v < 1) (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ B < |scalarResidual v t| / |t| := by
  let a := max 1 B
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  have he : 0 < 1 - v := by linarith
  let x := a ^ (1 / (1-v))
  have hx : 0 < x := by unfold x; positivity
  let t := min (δ/2) (1/x)
  have ht : 0 < t := by unfold t; positivity
  have h : a ≤ t ^ (v-1) := by
    have hu : x ≤ t⁻¹ := by
      rw [le_inv_comm₀ hx ht, ← one_div]
      exact min_le_right _ _
    have hl := Real.rpow_le_rpow hx.le hu he.le
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub] at hl
    unfold x at hl
    rwa [← Real.rpow_mul ha.le, one_div, inv_mul_cancel₀ he.ne',Real.rpow_one] at hl
  refine ⟨t,ht,lt_of_le_of_lt (min_le_left _ _) (by linarith),?_⟩
  rw [scalarResidual,abs_of_pos ht, if_pos ht,one_mul,
    abs_of_pos (by positivity), add_div,div_self ht.ne', ← Real.rpow_sub_one ht.ne']
  linarith [show B ≤ a from le_max_right _ _]

end Saddle.Stochastic
