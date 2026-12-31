import Saddle.Holder
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Proximal map on the whole space

For a finite convex remainder equipped with any subgradient selection we construct the
proximal map by minimizing on an explicit ball. This works even if the given selection
jumps at the optimum.
-/
noncomputable section
namespace Saddle.Holder

open Filter Metric
open scoped RealInnerProductSpace Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : E → ℝ} {s : E → E} {τ : ℝ}

theorem convex_segment (hs : ∀ x, Supports p x (s x)) (x y : E) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    p (x + t • (y - x)) ≤ (1 - t) * p x + t * p y := by
  let z := x + t • (y - x)
  have hx := hs z x
  have hy := hs z y
  have hx' : x - z = -(t • (y - x)) := by unfold z; abel
  have hy' : y - z = y - x - t • (y - x) := by unfold z; abel
  rw [hx', inner_neg_right, real_inner_smul_right] at hx
  rw [hy', inner_sub_right, real_inner_smul_right] at hy
  change p z ≤ _
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hy ht]

/-- Minimize the actual proximal objective, first on a ball and then globally. -/
theorem prox_min [FiniteDimensional ℝ E] (hs : ∀ x, Supports p x (s x))
    (ht : 0 < τ) (u : E) :
    ∃ x, ∀ y, τ * p x + ‖x - u‖ ^ 2 / 2 ≤ τ * p y + ‖y - u‖ ^ 2 / 2 := by
  let F (z : E) := τ * p z + ‖z - u‖ ^ 2 / 2
  let r := 2 * τ * ‖s u‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hu := mem_closedBall_self (x := u) hr
  have hsc : LowerSemicontinuousOn F (closedBall u r) := by
    intro x _ a ha
    let L (y : E) := τ * (p x + ⟪s x, y - x⟫) + ‖y - u‖ ^ 2 / 2
    have hc : Continuous L := by unfold L; fun_prop
    have hl : a < L x := by simpa [L, F] using ha
    have he : ∀ᶠ y in 𝓝 x, a < L y := hc.continuousAt.eventually (lt_mem_nhds hl)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
    exact hy.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left (hs x y) ht.le) _)
  obtain ⟨x, _, hx⟩ := hsc.exists_isMinOn ⟨u, hu⟩ (isCompact_closedBall _ _)
  refine ⟨x, fun y ↦ ?_⟩
  by_cases hy : y ∈ closedBall u r
  · exact hx hy
  apply (hx hu).trans
  change τ * p u + ‖u - u‖ ^ 2 / 2 ≤ _
  rw [sub_self, norm_zero]
  rw [mem_closedBall, dist_eq_norm_sub, not_le] at hy
  unfold r at hy
  have hip := neg_le_abs ⟪s u, y - u⟫ |>.trans (abs_real_inner_le_norm _ _)
  linarith only [mul_le_mul_of_nonneg_right hy.le (norm_nonneg (y - u)),
    mul_le_mul_of_nonneg_left hip ht.le, mul_le_mul_of_nonneg_left (hs u y) ht.le]

/-- The selected subgradient at the minimizer is not required to be the certificate. -/
theorem prox_support (hs : ∀ x, Supports p x (s x)) (ht : 0 < τ) {u x : E}
    (hx : ∀ y, τ * p x + ‖x - u‖ ^ 2 / 2 ≤ τ * p y + ‖y - u‖ ^ 2 / 2) :
    Supports p x (τ⁻¹ • (u - x)) := by
  intro y
  let d := y - x
  have inc (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      τ * p x + ⟪u - x, d⟫ ≤ τ * p y + t * ‖d‖ ^ 2 / 2 := by
    have h := hx (x + t • d)
    rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht0.le, mul_pow] at h
    have hm : p (x + t • d) ≤ (1 - t) * p x + t * p y :=
      convex_segment hs x y ht0.le ht1
    rw [← neg_sub x u, inner_neg_left]
    apply le_of_mul_le_mul_left _ ht0
    linarith only [h, mul_le_mul_of_nonneg_left hm ht.le]
  have h0 : τ * p x + ⟪u - x, d⟫ ≤ τ * p y + 0 * ‖d‖ ^ 2 / 2 := by
    have hc : Continuous (fun t : ℝ ↦ τ * p y + t * ‖d‖ ^ 2 / 2) := by fun_prop
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := τ * p x + ⟪u - x, d⟫))
      (hc.continuousAt.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with t ht0 ht1
    exact inc t ht0 (le_of_lt ht1)
  rw [real_inner_smul_left, ← div_eq_inv_mul]
  change p x + ⟪u - x, d⟫ / τ ≤ p y
  rw [← le_sub_iff_add_le', div_le_iff₀ ht]
  linarith only [h0]

private theorem prox_distance {x y u w : E} (ht : 0 < τ)
    (hx : Supports p x (τ⁻¹ • (u - x))) (hy : Supports p y (τ⁻¹ • (w - y))) :
    ‖x - y‖ ≤ ‖u - w‖ := by
  have h := hx.mono hy
  rw [← smul_sub, real_inner_smul_left] at h
  have hi := nonneg_of_mul_nonneg_right h (inv_pos.mpr ht)
  rw [show u - x - (w - y) = (u - w) - (x - y) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hi
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (u - w) (x - y))
  rcases (norm_nonneg (x - y)).eq_or_lt with he | hp
  · rw [← he]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hp
  linarith only [hb, hi]

/-- The proximal map is well-defined and nonexpansive. -/
theorem prox_map [FiniteDimensional ℝ E] (hs : ∀ x, Supports p x (s x)) (ht : 0 < τ) :
    ∃ P : E → E, (∀ u x, P u = x ↔ Supports p x (τ⁻¹ • (u - x))) ∧
      (∀ u w, ‖P u - P w‖ ≤ ‖u - w‖) := by
  choose P hP using prox_min hs ht
  have hd (u : E) := prox_support hs ht (hP u)
  refine ⟨P, ?_, fun u w ↦ prox_distance ht (hd u) (hd w)⟩
  intro u x
  constructor
  · rintro rfl
    exact hd u
  intro hx
  have h := prox_distance ht (hd u) hx
  simpa [sub_eq_zero] using h

end Saddle.Holder
