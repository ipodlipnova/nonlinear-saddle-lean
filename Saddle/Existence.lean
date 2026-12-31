import Saddle.Residual
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Roots and termination for the relative residual solver

The forward map is used only to establish existence. The solver uses the given
halving routine and a recursion depth determined entirely by the Lipschitz bounds.
-/

noncomputable section
namespace Saddle.Residual

open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A strongly monotone Lipschitz operator has a unique zero on a real Hilbert space.
The step size `m / K²` makes the forward map contract by `√(1 - m² / K²)`. -/
theorem strong_lipschitz_zero [CompleteSpace E] (F : E → E) {m K : ℝ}
    (hm : 0 < m) (hmK : m ≤ K)
    (hs : ∀ x y, m * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫)
    (hl : ∀ x y, ‖F x - F y‖ ≤ K * ‖x - y‖) :
    ∃! r, F r = 0 := by
  have hK := hm.trans_le hmK
  let τ := m / K ^ 2
  have ht : 0 < τ := by unfold τ; positivity
  have htK : τ * K ^ 2 = m := div_mul_cancel₀ _ (by positivity)
  have hq : 0 ≤ 1 - τ * m := by
    unfold τ
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul, ← sq]
    exact (sq_le_sq₀ hm.le hK.le).mpr hmK
  let q : ℝ≥0 := ⟨Real.sqrt (1 - τ * m), Real.sqrt_nonneg _⟩
  let T : E → E := fun x ↦ x - τ • F x
  have hc : ContractingWith q T := by
    constructor
    · change Real.sqrt (1 - τ * m) < (1 : ℝ)
      rw [Real.sqrt_lt' one_pos]
      linarith only [mul_pos ht hm]
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm_sub, dist_eq_norm_sub]
      change ‖T x - T y‖ ≤ Real.sqrt (1 - τ * m) * ‖x - y‖
      have he : T x - T y = (x - y) - τ • (F x - F y) := by
        unfold T
        rw [smul_sub]
        abel
      rw [← sq_le_sq₀ (by positivity) (by positivity), he, mul_pow, Real.sq_sqrt hq,
        norm_sub_sq_real, real_inner_smul_right, real_inner_comm (F x - F y),
        norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
      have hb := pow_le_pow_left₀ (norm_nonneg _) (hl x y) 2
      have heq : τ ^ 2 * (K * ‖x - y‖) ^ 2 = τ * m * ‖x - y‖ ^ 2 := by
        rw [mul_pow, sq τ, mul_assoc, ← mul_assoc τ (K ^ 2), htK, mul_assoc]
      linarith only [mul_le_mul_of_nonneg_left (hs x y) ht.le,
        mul_le_mul_of_nonneg_left hb (sq_nonneg τ), heq]
  have fixed (x : E) : Function.IsFixedPt T x ↔ F x = 0 := by
    change x - τ • F x = x ↔ F x = 0
    rw [sub_eq_self, smul_eq_zero_iff_right ht.ne']
  exact ⟨ContractingWith.fixedPoint T hc, (fixed _).mp hc.fixedPoint_isFixedPt,
    fun x hx ↦ hc.fixedPoint_unique' ((fixed x).mpr hx) hc.fixedPoint_isFixedPt⟩

variable (C : Fin 3 → E → E) (L : Fin 3 → ℝ)

/-- The shift cancels and the norms of the remaining components add. -/
theorem op_lipschitz (hl : Lip C L) (m : ℝ) (hm : 0 < m) (β : E) (I : Ids) (x y : E) :
    ‖op C m β I x - op C m β I y‖ ≤ (m + ∑ a ∈ I, |L a|) * ‖x - y‖ := by
  have he : op C m β I x - op C m β I y =
      m • (x - y) + ∑ a ∈ I, (C a x - C a y) := by
    unfold op
    rw [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [he, add_mul, Finset.sum_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg hm.le]
  refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
  intro a _
  exact (hl a x y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

/-- Unique solvability at every regularization level and for every active subset. -/
theorem unique_root [CompleteSpace E] (h : Mono C) (hl : Lip C L)
    (m : ℝ) (hm : 0 < m) (β : E) (I : Ids) : ∃! r, op C m β I r = 0 := by
  have hK : m ≤ m + ∑ a ∈ I, |L a| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact strong_lipschitz_zero _ hm hK (strong C h m β I) (op_lipschitz C L hl m hm β I)

/-- The root hypothesis of the recursive certificate follows from the operator data. -/
theorem hasRoots [CompleteSpace E] (h : Mono C) (hl : Lip C L) : HasRoots C :=
  fun m hm β I ↦ (unique_root C L h hl m hm β I).exists

/-- A single finite depth works for all initial active sets at a given scale. -/
theorem exists_enough (m : ℝ) (hm : 0 < m) : ∃ n, ∀ I, Enough L n m I := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((∑ a, |L a|) / m) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n + 1, fun I a _ ↦ ⟨Nat.succ_pos _, ?_⟩⟩
  calc
    L a ≤ |L a| := le_abs_self _
    _ ≤ ∑ j, |L j| := Finset.single_le_sum (fun j _ ↦ abs_nonneg (L j)) (Finset.mem_univ a)
    _ ≤ 2 ^ n * m := ((div_lt_iff₀ hm).mp hn).le
    _ ≤ 2 ^ (n + 1) * m := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hm.le

/-- The least uniform depth at the normalized initial scale depends only on the bounds. -/
def fuel : ℕ := by
  classical
  exact Nat.find (exists_enough L 1 one_pos)

theorem fuel_enough (I : Ids) : Enough L (fuel L) 1 I := by
  classical
  exact Nat.find_spec (exists_enough L 1 one_pos) I

/-- Relative residual guarantee with neither roots nor recursion depth supplied by the caller. -/
theorem relative_complete [CompleteSpace E] (half : Half E) (h : Mono C) (hl : Lip C L)
    (hc : Contracts C half) (β : E) (I : Ids) (u : E) :
    let v := solve C L half (fuel L) 1 β I u
    ‖op C 1 β I v‖ ≤ 1 / 16 * ‖v - u‖ :=
  relative C L half h hl (hasRoots C L h hl) hc (fuel L) β I u (fuel_enough L I)

end Saddle.Residual
