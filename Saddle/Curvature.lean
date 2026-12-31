import Saddle.Chain
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Global curvature of the smooth endpoint interaction

The finite products carry their standard maximum norms. A bound for the bilinear
operator norm in these norms also controls every pair of Euclidean unit vectors.
-/

noncomputable section
namespace Saddle.Curvature
open Saddle.Chain Real Filter
open scoped Topology

abbrev Triple := ℝ × ℝ × ℝ
abbrev Quad := ℝ × ℝ × ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global operator norm bound on the second Fréchet derivative. -/
def BoundedHessian (f : E → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C

/-- Outside a compact ball, positive dilations preserve the second derivative of an
eventually degree-two homogeneous function. Rescale every exterior point to radius three. -/
theorem homogeneous_bound [ProperSpace E] {f : E → ℝ} (hf : ContDiff ℝ (2 : ℕ) f)
    (h : ∀ (c : ℝ), 1 ≤ c → ∀ x, 2 < ‖x‖ → f (c • x) = c ^ 2 * f x) :
    BoundedHessian f := by
  have hc : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 3).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 3
  · exact hC x (by simpa using hx)
  let c := ‖x‖ / 3
  have hc1 : 1 ≤ c := by unfold c; linarith
  have hcp : 0 < c := by linarith
  let y := c⁻¹ • x
  have hy : ‖y‖ = 3 := by
    unfold y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcp),
      inv_mul_eq_div, div_eq_iff hcp.ne']
    unfold c
    ring
  have he : (fun z ↦ f (c • z)) =ᶠ[𝓝 y] (fun z ↦ c ^ 2 • f z) := by
    filter_upwards [(continuousAt_const (y := (2 : ℝ))).eventually_lt
      (continuous_norm.continuousAt (x := y)) (by linarith)] with z hz
    exact h c hc1 z hz
  have hd := (he.iteratedFDeriv ℝ 2).self_of_nhds
  rw [iteratedFDeriv_comp_const_smul c hf,
    iteratedFDeriv_const_smul_apply' hf.contDiffAt] at hd
  have heq := (smul_right_inj (pow_ne_zero 2 hcp.ne')).mp hd
  rw [show c • y = x from smul_inv_smul₀ hcp.ne' x] at heq
  rw [heq]
  exact hC y (by simpa using hy.le)

theorem angular_scale {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    angular (c * s) (c * t) = c ^ 2 * angular s t := by
  by_cases hs : s = 0
  · simp [hs, angular]
  have he : 5 * (c * s) ^ 2 / ((c * s) ^ 2 + (c * t) ^ 2) =
      5 * s ^ 2 / (s ^ 2 + t ^ 2) := by
    field_simp
  unfold angular
  rw [he]
  ring

theorem angular_deriv_scale {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    deriv (fun l ↦ angular l (c * t)) (c * s) = c * deriv (fun l ↦ angular l t) s := by
  have he := congrArg (fun f : ℝ → ℝ ↦ deriv f s)
    (show (fun l ↦ angular (c * l) (c * t)) = (fun l ↦ c ^ 2 * angular l t)
      from funext (fun l ↦ angular_scale hc l t))
  rw [deriv_comp_mul_left c (fun l ↦ angular l (c * t)), smul_eq_mul,
    deriv_const_mul_field] at he
  apply mul_left_cancel₀ hc.ne'
  rw [he, sq, mul_assoc]

theorem patch_scale {c : ℝ} (hc : 0 < c) (s t u : ℝ) :
    patch (c * s) (c * t) (c * u) = c ^ 2 * patch s t u := by
  by_cases hs : s = 0
  · simp [patch, hs]
  rw [patch, if_neg (mul_ne_zero hc.ne' hs), patch, if_neg hs,
    angular_deriv_scale hc, angular_scale hc, mul_div_mul_left _ _ hc.ne']
  ring

theorem crop_large {z : Triple} (hz : 2 < ‖z‖) : crop z.1 z.2.1 z.2.2 = 1 := by
  simp only [Prod.norm_def, Real.norm_eq_abs, lt_max_iff, lt_abs] at hz
  have he : 2 ≤ √(z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rcases hz with (h|h)|((h|h)|(h|h)) <;>
      nlinarith [sq_nonneg z.1, sq_nonneg z.2.1, sq_nonneg z.2.2]
  exact smoothTransition.one_of_one_le (by linarith)

theorem regularPatch_bound : BoundedHessian regularPatch := by
  apply homogeneous_bound (regularPatch_smooth 2)
  intro c hc z hz
  have hcp : 0 < c := by linarith
  have hcz : 2 < ‖c • z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcp]
    nlinarith
  rw [regularPatch, crop_large hcz, regularPatch, crop_large hz, one_mul, one_mul]
  exact patch_scale hcp _ _ _

theorem pullback {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (L : D →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ (2 : ℕ) f) (hb : BoundedHessian f) :
    BoundedHessian (f ∘ L) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C * ‖L‖ ^ 2, fun z ↦ ?_⟩
  rw [L.iteratedFDeriv_comp_right hf z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa using mul_le_mul_of_nonneg_right (hC (L z)) (sq_nonneg ‖L‖)

/-- The two linear maps into the regularized patch. -/
def left : Quad →L[ℝ] Triple where
  toFun p := (p.1 - p.2.2.1, p.2.1 - p.2.2.2, p.2.2.1)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring
  cont := by fun_prop

def right : Quad →L[ℝ] Triple where
  toFun p := (p.2.1 - p.2.2.2, p.1 - p.2.2.1, p.2.2.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring
  cont := by fun_prop

def skew (p : Quad) := p.1 * p.2.2.2 - p.2.2.1 * p.2.1

def core (p : Quad) := cropped p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Pulling back both global patch estimates handles the unbounded region where one
patch is near its cutoff and the full four-dimensional point is arbitrarily far away. -/
theorem core_bound : BoundedHessian core := by
  have hs : ContDiff ℝ (2 : ℕ) skew := by unfold skew; fun_prop
  have h0 : BoundedHessian skew := by
    apply homogeneous_bound hs
    intro c _ z _
    simp [skew]
    ring
  have hl := (regularPatch_smooth 2).comp left.contDiff
  have hr := (regularPatch_smooth 2).comp right.contDiff
  obtain ⟨C, hC⟩ := h0
  obtain ⟨A, hA⟩ := pullback left (regularPatch_smooth 2) regularPatch_bound
  obtain ⟨B, hB⟩ := pullback right (regularPatch_smooth 2) regularPatch_bound
  refine ⟨C + A + B, fun z ↦ ?_⟩
  have he : core = skew + regularPatch ∘ left - regularPatch ∘ right := rfl
  have ha : ContDiff ℝ (2 : ℕ) (skew + regularPatch ∘ left) := hs.add hl
  rw [he, iteratedFDeriv_sub_apply ha.contDiffAt hr.contDiffAt,
    iteratedFDeriv_add_apply hs.contDiffAt hl.contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hC z) (hA z))) (hB z))

/-- The actual endpoint function Φ, with both radial cutoffs. -/
def Phi (p : Quad) := coupling p.1 p.2.1 p.2.2.1 p.2.2.2

theorem Phi_eq_core {z : Quad} (hz : 4 < ‖z‖) : Phi z = core z := by
  simp only [Prod.norm_def, Real.norm_eq_abs, lt_max_iff, lt_abs] at hz
  have he : 4 ≤ √(z.1 ^ 2 + z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rcases hz with (h|h)|((h|h)|((h|h)|(h|h))) <;>
      nlinarith [sq_nonneg z.1, sq_nonneg z.2.1, sq_nonneg z.2.2.1, sq_nonneg z.2.2.2]
  rw [Phi, coupling, outerGate, smoothTransition.one_of_one_le (by linarith), one_mul]
  rfl

theorem Phi_bound : BoundedHessian Phi := by
  have hs : ContDiff ℝ (2 : ℕ) Phi := coupling_smooth 2
  have hc : Continuous (iteratedFDeriv ℝ 2 Phi) := hs.continuous_iteratedFDeriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Quad) 4).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨B, hB⟩ := core_bound
  refine ⟨max C B, fun z ↦ ?_⟩
  rcases le_or_gt ‖z‖ 4 with hz | hz
  · exact (hC z (by simpa using hz)).trans (le_max_left _ _)
  have he : Phi =ᶠ[𝓝 z] core := by
    filter_upwards [(continuousAt_const (y := (4 : ℝ))).eventually_lt
      (continuous_norm.continuousAt (x := z)) hz] with p hp
    exact Phi_eq_core hp
  rw [(he.iteratedFDeriv ℝ 2).self_of_nhds]
  exact (hB z).trans (le_max_right _ _)

/-- The single absolute constant used in the block curvature argument. -/
theorem common_bound : ∃ C : ℝ, 1 ≤ C ∧
    (∀ p, ‖iteratedFDeriv ℝ 2 regularPatch p‖ ≤ C) ∧
    (∀ p, ‖iteratedFDeriv ℝ 2 Phi p‖ ≤ C) := by
  obtain ⟨A, hA⟩ := regularPatch_bound
  obtain ⟨B, hB⟩ := Phi_bound
  exact ⟨max 1 (max A B), le_max_left _ _,
    fun p ↦ (hA p).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun p ↦ (hB p).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Euclidean lengths in the order of the coordinates of K* and Φ. -/
def len3 (p : Triple) := √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)

def len4 (p : Quad) := √(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2)

theorem norm_le_len3 (p : Triple) : ‖p‖ ≤ len3 p := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, len3]
  refine ⟨Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_⟩ <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]

theorem norm_le_len4 (p : Quad) : ‖p‖ ≤ len4 p := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, len4]
  refine ⟨Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_⟩ <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2.1, sq_nonneg p.2.2.2]

theorem eval_bound {f : E → ℝ} {C : ℝ} {L : E → ℝ} (hL : ∀ p, ‖p‖ ≤ L p)
    (hf : ∀ p, ‖iteratedFDeriv ℝ 2 f p‖ ≤ C) (p u v : E) :
    |iteratedFDeriv ℝ 2 f p ![u,v]| ≤ C * (L u * L v) := by
  have he := (iteratedFDeriv ℝ 2 f p).le_opNorm ![u,v]
  rw [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero] at he
  exact he.trans (mul_le_mul (hf p)
    (mul_le_mul (hL u) (hL v) (norm_nonneg _) ((norm_nonneg _).trans (hL u)))
    (by positivity) ((norm_nonneg _).trans (hf p)))

/-- The same constant controls all mixed directional evaluations in Euclidean coordinates. -/
theorem euclidean_bound : ∃ C : ℝ, 1 ≤ C ∧
    (∀ p u v, |iteratedFDeriv ℝ 2 regularPatch p ![u,v]| ≤ C * (len3 u * len3 v)) ∧
    (∀ p u v, |iteratedFDeriv ℝ 2 Phi p ![u,v]| ≤ C * (len4 u * len4 v)) := by
  obtain ⟨C, hC, hA, hB⟩ := common_bound
  exact ⟨C, hC, eval_bound norm_le_len3 hA, eval_bound norm_le_len4 hB⟩

end Saddle.Curvature
