import Saddle.HolderProx

/-!
# Existence and uniqueness of the nonsmooth inclusion

The complete range of step sizes from Section 5 is admissible. A fixed subgradient
selection guarantees existence of the proximal map, but the inclusion itself uses all
supporting subgradients.
-/
noncomputable section
namespace Saddle.Holder
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : E → ℝ} {s : E → E} {T : E → E} {K τ : ℝ}

/-- Contraction of a nonexpansive map after a forward step. -/
theorem forward_contraction (hk : 1 ≤ K) (ht : 0 < τ) (htu : τ < 2 / K ^ 2)
    (hs : ∀ x y, ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫)
    (hl : ∀ x y, ‖T x - T y‖ ≤ K * ‖x - y‖)
    {P : E → E} (hp : ∀ u w, ‖P u - P w‖ ≤ ‖u - w‖) :
    ∃ q : ℝ≥0, ContractingWith q (fun x ↦ P (x - τ • T x)) := by
  have hk' : 0 < K := lt_of_lt_of_le one_pos hk
  have hlo : 0 ≤ 1 - 2 * τ + τ ^ 2 * K ^ 2 := by
    have h2 := pow_le_pow_left₀ zero_le_one hk 2
    linarith only [sq_nonneg (1 - τ), mul_le_mul_of_nonneg_left h2 (sq_nonneg τ)]
  refine ⟨⟨Real.sqrt _, Real.sqrt_nonneg (1 - 2 * τ + τ ^ 2 * K ^ 2)⟩, ?_, ?_⟩
  · change Real.sqrt _ < (1 : ℝ)
    rw [Real.sqrt_lt' one_pos]
    linarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp htu) ht]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm_sub, dist_eq_norm_sub]
  apply (hp _ _).trans
  change ‖x - τ • T x - (y - τ • T y)‖ ≤
    Real.sqrt (1 - 2 * τ + τ ^ 2 * K ^ 2) * ‖x - y‖
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt hlo,
    show x - τ • T x - (y - τ • T y) = (x - y) - τ • (T x - T y) by rw [smul_sub]; abel,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm (T x - T y),
    norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (hs x y) ht.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hl x y) 2) (sq_nonneg τ)]

theorem prox_contraction [FiniteDimensional ℝ E]
    (hd : ∀ x, Supports p x (s x)) (hk : 1 ≤ K) (ht : 0 < τ) (htu : τ < 2 / K ^ 2)
    (hs : ∀ x y, ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫)
    (hl : ∀ x y, ‖T x - T y‖ ≤ K * ‖x - y‖) :
    ∃ F : E → E, (∀ x, Function.IsFixedPt F x ↔ Supports p x (-(T x))) ∧
      ∃ q : ℝ≥0, ContractingWith q F := by
  obtain ⟨P, hp, hn⟩ := prox_map hd ht
  refine ⟨fun x ↦ P (x - τ • T x), ?_, forward_contraction hk ht htu hs hl hn⟩
  intro x
  change P (x - τ • T x) = x ↔ _
  rw [hp, sub_right_comm, sub_self, zero_sub, smul_neg, smul_smul, inv_mul_cancel₀ ht.ne',
    one_smul]

/-- The subgradient inclusion has a unique solution, even for a nonsmooth remainder. -/
theorem inclusion [FiniteDimensional ℝ E] (hd : ∀ x, Supports p x (s x))
    {Φ : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hm : ∀ x y, 0 ≤ ⟪Φ x - Φ y, x - y⟫)
    (hl : ∀ x y, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) :
    ∃! x, Supports p x (-(x + Φ x)) := by
  let T (x : E) := x + Φ x
  have he (x y : E) : T x - T y = (x - y) + (Φ x - Φ y) := by unfold T; abel
  have hs (x y : E) : ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫ := by
    rw [he, inner_add_left, real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (hm x y)
  have hk (x y : E) : ‖T x - T y‖ ≤ (1 + L) * ‖x - y‖ := by
    rw [he, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hl x y))
  have ht : 1 / (1 + L) ^ 2 < 2 / (1 + L) ^ 2 :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  obtain ⟨F, hF, q, hq⟩ :=
    prox_contraction hd (le_add_of_nonneg_right hL) (by positivity) ht hs hk
  refine ⟨ContractingWith.fixedPoint F hq, (hF _).mp hq.fixedPoint_isFixedPt, ?_⟩
  intro x hx
  exact hq.fixedPoint_unique' ((hF x).mpr hx) hq.fixedPoint_isFixedPt

/-- Fixed-comparator lower bound used in the restarted sliding argument. -/
theorem fixed_comparator {x a : E} (hx : Supports p x (-(x + a))) (y : E) :
    ‖y - x‖ ^ 2 / 2 ≤ (p y + ‖y‖ ^ 2 / 2) - (p x + ‖x‖ ^ 2 / 2) + ⟪a, y - x⟫ := by
  have h := hx y
  rw [inner_neg_left, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_rev, norm_sub_sq_real]
  linarith only [h]

end Saddle.Holder
