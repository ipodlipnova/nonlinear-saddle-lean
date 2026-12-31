import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The asymmetric outer step and its contraction

We work after normalization, over arbitrary real inner product spaces. Write
`H x y = ‖y‖²/2 - ‖x‖²/2 - G x y`, so that `w = -∇ₓH` and `e = ∇ᵧH`.
At a computed state the conjugate term can be evaluated directly at its witness
`x`. The strong upper support of `H` in the first variable justifies comparison
to every other witness. Thus the proof needs no separate maximization oracle.

The proof is conditional on a sequence satisfying the equations of §3. It proves
the energy estimate of §4, including both explicit and implicit gradients.
-/

noncomputable section
namespace Saddle.Energy
open scoped RealInnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- First-order lower and upper models of a normalized convex remainder. -/
structure Smooth (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  val : V → ℝ
  grad : V → V
  L : ℝ
  lower : ∀ a b, val a + ⟪grad a, b - a⟫ ≤ val b
  upper : ∀ a b, val b ≤ val a + ⟪grad a, b - a⟫ + L / 2 * ‖b - a‖ ^ 2

/-- First-order hypotheses for the two sections, with stationarity at the saddle. -/
structure Problem (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  p : Smooth X
  q : Smooth Y
  H : X → Y → ℝ
  w : X → Y → X
  e : X → Y → Y
  xs : X
  ys : Y
  upperX : ∀ x y a, H a y ≤ H x y - ⟪w x y, a - x⟫ - ‖a - x‖ ^ 2 / 2
  lowerY : ∀ x y b, H x y + ⟪e x y, b - y⟫ + ‖b - y‖ ^ 2 / 2 ≤ H x b
  statX : w xs ys = -p.grad xs
  statY : e xs ys = -q.grad ys

private theorem quadratic (a x : X) :
    ‖a‖ ^ 2 / 2 = ‖x‖ ^ 2 / 2 + ⟪x, a - x⟫ + ‖a - x‖ ^ 2 / 2 := by
  rw [norm_sub_rev a x, norm_sub_sq_real x a, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

/-- Subtracting the unit quadratic from a function with a two-sided model. -/
def Smooth.remainder (f : X → ℝ) (df : X → X) (L : ℝ)
    (lo : ∀ x a, f x + ⟪df x, a - x⟫ + ‖a - x‖ ^ 2 / 2 ≤ f a)
    (up : ∀ x a, f a ≤ f x + ⟪df x, a - x⟫ + L / 2 * ‖a - x‖ ^ 2) : Smooth X where
  val x := f x - ‖x‖ ^ 2 / 2
  grad x := df x - x
  L := L - 1
  lower x a := by
    rw [inner_sub_left]
    linarith only [lo x a, quadratic a x]
  upper x a := by
    rw [inner_sub_left]
    linarith only [up x a, quadratic a x]

/-- Construction from a normalized convex-concave coupling with section gradients.
No joint convexity or second derivatives are assumed. -/
def Problem.ofCoupling (p : Smooth X) (q : Smooth Y)
    (G : X → Y → ℝ) (gx : X → Y → X) (gy : X → Y → Y) (xs : X) (ys : Y)
    (cx : ∀ x y a, G x y + ⟪gx x y, a - x⟫ ≤ G a y)
    (cy : ∀ x y b, G x b ≤ G x y + ⟪gy x y, b - y⟫)
    (sx : xs + gx xs ys = -p.grad xs) (sy : ys - gy xs ys = -q.grad ys) :
    Problem X Y where
  p := p
  q := q
  H x y := ‖y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - G x y
  w x y := x + gx x y
  e x y := y - gy x y
  xs := xs
  ys := ys
  upperX x y a := by
    rw [inner_add_left]
    linarith only [cx x y a, quadratic a x]
  lowerY x y b := by
    rw [inner_sub_left]
    linarith only [cy x y b, quadratic b y]
  statX := sx
  statY := sy

/-- The iterate retains the witness `x` of the stored vector `w x y`.
At time zero its value is immaterial because its coefficient vanishes. -/
structure State (X Y : Type*) where
  x : X
  b : X
  y : Y
  u : X
  v : Y

variable (F : Problem X Y)

/-- The sum `g(y) - R(x,y)`. -/
def Problem.K (x : X) (y : Y) : ℝ := F.H x y + F.q.val y

/-- The Bregman remainder of `p` at the saddle. -/
def Problem.D (b : X) : ℝ :=
  F.p.val b - F.p.val F.xs - ⟪F.p.grad F.xs, b - F.xs⟫

/-- The potential term multiplied by the triangular weight in §4. -/
def gap (t : State X Y) : ℝ :=
  ⟪F.w t.x t.y, t.x - F.xs⟫ + F.K t.x t.y - F.K F.xs F.ys + F.D t.b

/-- The potential including the two quadratic terms. -/
def energy (B A : ℝ) (t : State X Y) : ℝ :=
  A * gap F t + B / 2 * ‖t.u - F.xs‖ ^ 2 + B * ‖t.v - F.ys‖ ^ 2

/-- Interpolation with weight `i / A`, written without division. -/
def Mix (A i : ℝ) (b a x : X) : Prop := A • b = (A - i) • a + i • x

/-- The squared inner residual inequality of §3, multiplied by `A * B`. -/
def Residual (B A : ℝ) (r dx : X) (d dy : Y) : Prop :=
  ‖r + B • dx‖ ^ 2 + A * ‖d + B • dy‖ ^ 2 ≤
    B ^ 2 / 256 * (‖dx‖ ^ 2 + A * ‖dy‖ ^ 2)

/-- Equations of one outer iteration. In each disjunction the first case is implicit.
For an explicit gradient the proof only needs smoothness at most `B / 64 = n²`. -/
structure Step (B A i : ℝ) (s t : State X Y) (h : Y) (ξ : X) (η : Y) (r : X) (d : Y) :
    Prop where
  bar : Mix A i t.b s.b t.x
  center : Mix A i h s.y s.v
  pEval : ξ = t.b ∨ (Mix A i ξ s.b s.u ∧ F.p.L ≤ B / 64)
  qEval : η = t.y ∨ (η = h ∧ F.q.L ≤ B / 64)
  rEq : r = A • F.w t.x t.y - (A - i) • F.w s.x s.y + i • F.p.grad ξ
  dEq : d = F.e t.x t.y + F.q.grad η
  uEq : B • (s.u - t.u) = r
  vEq : (2 * B) • (s.v - t.v) = i • d
  residual : Residual B A r (t.x - s.u) d (t.y - h)

variable {F} {B A i : ℝ} {s t : State X Y} {h : Y} {ξ : X} {η : Y} {r : X} {d : Y}

private theorem Mix.inner {a b x : X} (m : Mix A i b a x) (v : X) :
    A * ⟪v, b⟫ = (A - i) * ⟪v, a⟫ + i * ⟪v, x⟫ := by
  unfold Mix at m
  simpa only [real_inner_smul_right, inner_add_right] using
    congrArg (fun z ↦ ⟪v, z⟫) m

private theorem smul_sq (c : ℝ) (z : X) : ‖c • z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Conversion from the two weighted norms in the inner stopping criterion. -/
theorem residual_iff {dx : X} {dy : Y} (hA : 0 < A) (hB : 0 < B) :
    Real.sqrt (A / B * ‖A⁻¹ • r + (B / A) • dx‖ ^ 2 + B⁻¹ * ‖d + B • dy‖ ^ 2) ≤
      Real.sqrt (B / A * ‖dx‖ ^ 2 + B * ‖dy‖ ^ 2) / 16 ↔ Residual B A r dx d dy := by
  have he : A⁻¹ • r + (B / A) • dx = A⁻¹ • (r + B • dx) := by
    rw [smul_add, smul_smul, div_eq_mul_inv, mul_comm B A⁻¹]
  rw [he, smul_sq, Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  unfold Residual
  rw [← mul_le_mul_iff_right₀ (mul_pos hA hB)]
  field_simp
  ring_nf

/-- A weighted Jensen estimate without a finite-sum representation of the mean. -/
theorem Mix.norm_sq {a b x : X} (m : Mix A i b a x) (hi : 0 ≤ i) (hAi : 0 ≤ A - i)
    (z : X) : A * ‖b - z‖ ^ 2 ≤ (A - i) * ‖a - z‖ ^ 2 + i * ‖x - z‖ ^ 2 := by
  have aux (w : X) : 2 * ⟪b - z, w - z⟫ ≤ ‖b - z‖ ^ 2 + ‖w - z‖ ^ 2 := by
    have hn := sq_nonneg ‖(b - z) - (w - z)‖
    rw [norm_sub_sq_real] at hn
    linarith only [hn]
  have eq : A * ‖b - z‖ ^ 2 =
      (A - i) * ⟪b - z, a - z⟫ + i * ⟪b - z, x - z⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_right]
    linarith only [m.inner (b - z)]
  linarith only [eq, mul_le_mul_of_nonneg_left (aux a) hAi, mul_le_mul_of_nonneg_left (aux x) hi]

/-- Coercivity for both the current witness and the unaveraged second coordinate. -/
theorem gap_lower (F : Problem X Y) (t : State X Y) :
    (‖t.x - F.xs‖ ^ 2 + ‖t.y - F.ys‖ ^ 2) / 2 ≤ gap F t := by
  have hx := F.upperX t.x t.y F.xs
  rw [norm_sub_rev F.xs t.x, ← neg_sub t.x F.xs, inner_neg_right] at hx
  have hy := F.lowerY F.xs F.ys t.y
  rw [F.statY, inner_neg_left] at hy
  unfold gap Problem.D Problem.K
  linarith only [hx, hy, F.p.lower F.xs t.b, F.q.lower F.ys t.y]

private theorem previous (F : Problem X Y) (s : State X Y) (x : X) :
    ⟪F.w s.x s.y, x - F.xs⟫ + F.K x s.y - F.K F.xs F.ys + F.D s.b ≤ gap F s := by
  have hx := F.upperX s.x s.y x
  unfold gap Problem.K
  simp only [inner_sub_right] at hx ⊢
  linarith only [hx, sq_nonneg ‖x - s.x‖]

private theorem at_saddle (F : Problem X Y) (x : X) :
    F.K x F.ys - F.K F.xs F.ys ≤ ⟪F.p.grad F.xs, x - F.xs⟫ - ‖x - F.xs‖ ^ 2 / 2 := by
  have hx := F.upperX F.xs F.ys x
  rw [F.statX, inner_neg_left] at hx
  unfold Problem.K
  linarith only [hx]

private theorem p_error (st : Step F B A i s t h ξ η r d)
    (hB : 0 < B) (hA : 0 < A) (hi2 : i ^ 2 ≤ 2 * A) :
    A * (F.p.L / 2 * ‖t.b - ξ‖ ^ 2) ≤ B / 64 * ‖t.x - s.u‖ ^ 2 := by
  rcases st.pEval with he | ⟨hm, hl⟩
  · rw [he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]
    positivity
  have he : A • (t.b - ξ) = i • (t.x - s.u) := by
    have hb := st.bar
    unfold Mix at hb hm
    rw [smul_sub, hb, hm, add_sub_add_left_eq_sub, smul_sub]
  have hs := congrArg (fun z ↦ ‖z‖ ^ 2) he
  simp only [smul_sq] at hs
  have hnorm : A * ‖t.b - ξ‖ ^ 2 ≤ 2 * ‖t.x - s.u‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hA
    linarith only [hs, mul_le_mul_of_nonneg_right hi2 (sq_nonneg ‖t.x - s.u‖)]
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hA.le (sq_nonneg ‖t.b - ξ‖)),
    mul_le_mul_of_nonneg_left hnorm hB.le]

/-- The model estimate for the averaged first coordinate. -/
theorem Step.p_model (st : Step F B A i s t h ξ η r d) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    A * F.D t.b - (A - i) * F.D s.b ≤
      i * ⟪F.p.grad ξ - F.p.grad F.xs, t.x - F.xs⟫ + B / 64 * ‖t.x - s.u‖ ^ 2 := by
  have up := F.p.upper ξ t.b
  have lo := F.p.lower ξ s.b
  have ls := F.p.lower ξ F.xs
  unfold Problem.D
  simp only [inner_sub_left, inner_sub_right] at up lo ls ⊢
  linarith only [st.bar.inner (F.p.grad ξ), st.bar.inner (F.p.grad F.xs),
    mul_le_mul_of_nonneg_left up hA.le, mul_le_mul_of_nonneg_left lo hAi,
    mul_le_mul_of_nonneg_left ls hi, p_error st hB hA hi2]

private theorem y_support (st : Step F B A i s t h ξ η r d) (hB : 0 < B) (z : Y) :
    F.K t.x t.y - F.K t.x z ≤ ⟪d, t.y - z⟫ + B / 128 * ‖t.y - h‖ ^ 2 := by
  have he : F.q.L / 2 * ‖t.y - η‖ ^ 2 ≤ B / 128 * ‖t.y - h‖ ^ 2 := by
    rcases st.qEval with hz | ⟨hz, hl⟩
    · rw [hz, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      positivity
    rw [hz]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖t.y - h‖)]
  have low := F.lowerY t.x t.y z
  have up := F.q.upper η t.y
  have lo := F.q.lower η z
  unfold Problem.K
  rw [st.dEq]
  simp only [inner_add_left, inner_sub_right] at low up lo ⊢
  linarith only [he, low, up, lo, sq_nonneg ‖z - t.y‖]

/-- The two comparison points for the second coordinate are `s.y` and `F.ys`. -/
theorem Step.y_model (st : Step F B A i s t h ξ η r d)
    (hB : 0 < B) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) :
    A * F.K t.x t.y - (A - i) * F.K t.x s.y - i * F.K t.x F.ys ≤
      A * ⟪d, t.y - h⟫ + i * ⟪d, s.v - F.ys⟫ + A * (B / 128 * ‖t.y - h‖ ^ 2) := by
  have lo := y_support st hB s.y
  have ls := y_support st hB F.ys
  simp only [inner_sub_right] at lo ls ⊢
  linarith only [st.center.inner d, mul_le_mul_of_nonneg_left lo hAi,
    mul_le_mul_of_nonneg_left ls hi]

/-- Cancellation of the saddle-point gradient and combination of both models. -/
theorem Step.gap_change (st : Step F B A i s t h ξ η r d) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    A * gap F t - (A - i) * gap F s + i / 2 * ‖t.x - F.xs‖ ^ 2 ≤
      ⟪r, t.x - F.xs⟫ + A * ⟪d, t.y - h⟫ + i * ⟪d, s.v - F.ys⟫ +
      B / 64 * ‖t.x - s.u‖ ^ 2 + A * (B / 128 * ‖t.y - h‖ ^ 2) := by
  have hp := st.p_model hB hA hi hAi hi2
  rw [inner_sub_left] at hp
  rw [st.rEq, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, gap]
  linarith only [hp, st.y_model hB hi hAi, mul_le_mul_of_nonneg_left (at_saddle F t.x) hi,
    mul_le_mul_of_nonneg_left (previous F s t.x) hAi]

private theorem update_identity {a b : X} (eq : B • (a - b) = r) (z : X) :
    B ^ 2 * (‖b - z‖ ^ 2 - ‖a - z‖ ^ 2) = ‖r‖ ^ 2 - 2 * B * ⟪r, a - z⟫ := by
  have he : B • (b - z) = B • (a - z) - r := by
    rw [← eq, ← smul_sub, sub_sub_sub_cancel_left]
  rw [mul_sub, ← smul_sq, he, norm_sub_sq_real, smul_sq, real_inner_smul_left,
    real_inner_comm r]
  ring

/-- The two squared update terms, before invoking the relative residual guarantee. -/
theorem Step.before_residual (st : Step F B A i s t h ξ η r d) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    2 * B * (energy F B A t - energy F B (A - i) s + i / 2 * ‖t.x - F.xs‖ ^ 2) ≤
      2 * B * ⟪r, t.x - s.u⟫ + ‖r‖ ^ 2 + 2 * A * B * ⟪d, t.y - h⟫ + A * ‖d‖ ^ 2 +
      B ^ 2 / 32 * ‖t.x - s.u‖ ^ 2 + A * B ^ 2 / 64 * ‖t.y - h‖ ^ 2 := by
  have hu := update_identity st.uEq F.xs
  have hv := update_identity st.vEq F.ys
  rw [smul_sq, real_inner_smul_left] at hv
  have hg := st.gap_change hB hA hi hAi hi2
  have he : ⟪r, t.x - F.xs⟫ = ⟪r, t.x - s.u⟫ + ⟪r, s.u - F.xs⟫ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  rw [he] at hg
  unfold energy
  linarith only [hu, hv, mul_le_mul_of_nonneg_left hg hB.le,
    mul_le_mul_of_nonneg_right hi2 (sq_nonneg ‖d‖)]

/-- Expand the metric residual as a bound on the update terms. -/
theorem Residual.expanded {dx : X} {dy : Y} (hr : Residual B A r dx d dy) :
    2 * B * ⟪r, dx⟫ + ‖r‖ ^ 2 + 2 * A * B * ⟪d, dy⟫ + A * ‖d‖ ^ 2 ≤
      -(255 / 256) * B ^ 2 * (‖dx‖ ^ 2 + A * ‖dy‖ ^ 2) := by
  unfold Residual at hr
  simp only [norm_add_sq_real, real_inner_smul_right, smul_sq] at hr
  linarith only [hr]

/-- The one-step energy bound, retaining the exact uniform slack from §4. -/
theorem Step.energy_drop (st : Step F B A i s t h ξ η r d) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    energy F B A t - energy F B (A - i) s + i / 2 * ‖t.x - F.xs‖ ^ 2 ≤
      -(247 / 256) * (B / 2) * (‖t.x - s.u‖ ^ 2 + A * ‖t.y - h‖ ^ 2) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * B by positivity)
  have hy : 0 ≤ A * B ^ 2 * ‖t.y - h‖ ^ 2 := by positivity
  linarith only [st.before_residual hB hA hi hAi hi2, st.residual.expanded, hy]

/-- The energy plus the squared error of the running average telescopes directly. -/
def augmented (F : Problem X Y) (B A : ℝ) (s : State X Y) : ℝ :=
  energy F B A s + A / 2 * ‖s.b - F.xs‖ ^ 2

theorem Step.augmented_le (st : Step F B A i s t h ξ η r d) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    augmented F B A t ≤ augmented F B (A - i) s := by
  have hdrop := st.energy_drop hB hA hi hAi hi2
  have hr : 0 ≤ B * (‖t.x - s.u‖ ^ 2 + A * ‖t.y - h‖ ^ 2) := by positivity
  unfold augmented
  linarith only [hdrop, hr, st.bar.norm_sq hi hAi F.xs]

/-- Triangular weights. -/
def mass (k : ℕ) : ℝ := (k : ℝ) * (k + 1 : ℝ) / 2

/-- Only steps before `k` need satisfy the scheme. No hypothesis on later states. -/
def Run (F : Problem X Y) (B : ℝ) (z : ℕ → State X Y) (k : ℕ) : Prop :=
  ∀ j < k, ∃ h ξ η r d, Step F B (mass (j + 1)) (j + 1 : ℝ) (z j) (z (j + 1)) h ξ η r d

variable {z : ℕ → State X Y} {k : ℕ}

/-- The telescoped potential bound for every finite run. -/
theorem Run.telescoped (run : Run F B z k) (hB : 0 < B) :
    augmented F B (mass k) (z k) ≤ augmented F B 0 (z 0) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    have prev : Run F B z k := fun j hj ↦ run j (Nat.lt_succ_of_lt hj)
    obtain ⟨h, ξ, η, r, d, st⟩ := run k (Nat.lt_succ_self k)
    have hdiff : mass (k + 1) - (k + 1 : ℝ) = mass k := by
      simp only [mass, Nat.cast_succ]
      ring
    have hA : 0 < mass (k + 1) := by
      simp only [mass, Nat.cast_succ]
      positivity
    have hAi : 0 ≤ mass (k + 1) - (k + 1 : ℝ) := by
      rw [hdiff]
      unfold mass
      positivity
    have hi2 : (k + 1 : ℝ) ^ 2 ≤ 2 * mass (k + 1) := by
      simp only [mass, Nat.cast_succ]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hs := st.augmented_le hB hA (by positivity) hAi hi2
    rw [hdiff] at hs
    exact hs.trans (ih prev)

/-- Squared Euclidean error of the output pair `(b, y)` after normalization. -/
def errorSq (F : Problem X Y) (s : State X Y) : ℝ :=
  ‖s.b - F.xs‖ ^ 2 + ‖s.y - F.ys‖ ^ 2

/-- Bound with the original constants, valid before rounding the step count. -/
theorem Run.error_bound (run : Run F B z k) (hB : 0 < B)
    (hu : (z 0).u = (z 0).b) (hv : (z 0).v = (z 0).y) :
    mass k / 2 * errorSq F (z k) ≤ B * errorSq F (z 0) := by
  have hA : 0 ≤ mass k := by unfold mass; positivity
  calc
    _ ≤ augmented F B (mass k) (z k) := by
      unfold augmented energy errorSq
      linarith only [mul_le_mul_of_nonneg_left (gap_lower F (z k)) hA,
        mul_nonneg hA (sq_nonneg ‖(z k).x - F.xs‖),
        mul_nonneg hB.le (sq_nonneg ‖(z k).u - F.xs‖),
        mul_nonneg hB.le (sq_nonneg ‖(z k).v - F.ys‖)]
    _ ≤ augmented F B 0 (z 0) := run.telescoped hB
    _ ≤ _ := by
      unfold augmented energy errorSq
      rw [hu, hv]
      linarith only [mul_nonneg hB.le (sq_nonneg ‖(z 0).b - F.xs‖)]

/-- A factor of two in Euclidean distance after at least `4 √B` outer steps. -/
theorem Run.contraction (run : Run F B z k) (hB : 0 < B)
    (hu : (z 0).u = (z 0).b) (hv : (z 0).v = (z 0).y)
    (hk : 4 * Real.sqrt B ≤ (k : ℝ)) :
    Real.sqrt (errorSq F (z k)) ≤ Real.sqrt (errorSq F (z 0)) / 2 := by
  have hmass : 8 * B ≤ mass k := by
    have hsq := pow_le_pow_left₀ (by positivity) hk 2
    rw [mul_pow, Real.sq_sqrt hB.le] at hsq
    unfold mass
    linarith only [hsq, Nat.cast_nonneg (α := ℝ) k]
  have hnn (j : ℕ) : 0 ≤ errorSq F (z j) := by unfold errorSq; positivity
  rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt (hnn 0)]
  apply le_of_mul_le_mul_left _ hB
  linarith only [run.error_bound hB hu hv, mul_le_mul_of_nonneg_right hmass (hnn k)]

/-- The ceiling and choice of `B` used in §3. -/
theorem contraction_at_ceil {n : ℝ} (hn : 1 ≤ n)
    (run : Run F (64 * n ^ 2) z ⌈4 * Real.sqrt (64 * n ^ 2)⌉₊)
    (hu : (z 0).u = (z 0).b) (hv : (z 0).v = (z 0).y) :
    Real.sqrt (errorSq F (z ⌈4 * Real.sqrt (64 * n ^ 2)⌉₊)) ≤
      Real.sqrt (errorSq F (z 0)) / 2 := by
  have hn0 : 0 < n := by linarith only [hn]
  exact run.contraction (by positivity) hu hv (Nat.le_ceil _)

/-! ## Small coupling and the correction in §5 -/

/-- Euclidean product, with no restriction on the dimensions. -/
abbrev Pair (X Y : Type*) := WithLp 2 (X × Y)

def Problem.saddle (F : Problem X Y) : Pair X Y := WithLp.toLp 2 (F.xs, F.ys)

/-- The full normalized field evaluated at the point used for the correction. -/
def Problem.field (F : Problem X Y) (v : Pair X Y) : Pair X Y :=
  WithLp.toLp 2 (F.w v.fst v.snd + F.p.grad v.fst, F.e v.fst v.snd + F.q.grad v.snd)

theorem Problem.field_saddle (F : Problem X Y) : F.field F.saddle = 0 := by
  change WithLp.toLp 2 (F.w F.xs F.ys + F.p.grad F.xs, F.e F.xs F.ys + F.q.grad F.ys) = 0
  rw [F.statX, F.statY, neg_add_cancel, neg_add_cancel]
  rfl

private theorem strong_coords (F : Problem X Y) (x a : X) (y b : Y) :
    ‖x - a‖ ^ 2 + ‖y - b‖ ^ 2 ≤
      ⟪F.w x y + F.p.grad x - (F.w a b + F.p.grad a), x - a⟫ +
      ⟪F.e x y + F.q.grad y - (F.e a b + F.q.grad b), y - b⟫ := by
  have hx := F.upperX x y a
  have ha := F.upperX a b x
  have hy := F.lowerY x y b
  have hb := F.lowerY a b y
  have hp := F.p.lower x a
  have hp' := F.p.lower a x
  have hq := F.q.lower y b
  have hq' := F.q.lower b y
  rw [norm_sub_rev a x] at hx
  rw [norm_sub_rev b y] at hy
  simp only [inner_sub_left, inner_add_left, inner_sub_right] at hx ha hy hb hp hp' hq hq' ⊢
  linarith only [hx, ha, hy, hb, hp, hp', hq, hq']

/-- The two pairs of section supports give strong monotonicity on the product. -/
theorem Problem.strong (F : Problem X Y) (v t : Pair X Y) :
    ‖v - t‖ ^ 2 ≤ ⟪F.field v - F.field t, v - t⟫ := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact strong_coords F v.fst t.fst v.snd t.snd

/-- The two mixed Lipschitz bounds, each relaxed to one when `c ≤ 1`. -/
structure UnitCross (F : Problem X Y) : Prop where
  x : ∀ a y b, ‖F.w a y - F.w a b‖ ≤ ‖y - b‖
  y : ∀ a x b, ‖F.e a b - F.e x b‖ ≤ ‖a - x‖

/-- The two independent section solves with their separate stopping criteria. -/
structure Sections (F : Problem X Y) (b v : Pair X Y) : Prop where
  x : ‖F.w v.fst b.snd + F.p.grad v.fst + (8 : ℝ) • (v.fst - b.fst)‖ ≤
    9 / 16 * ‖v.fst - b.fst‖
  y : ‖F.e b.fst v.snd + F.q.grad v.snd + (8 : ℝ) • (v.snd - b.snd)‖ ≤
    9 / 16 * ‖v.snd - b.snd‖

private theorem part_bound {a w p u : X} {D : ℝ}
    (hcross : ‖a - w‖ ≤ D) (hs : ‖w + p + (8 : ℝ) • u‖ ≤ 9 / 16 * ‖u‖) :
    ‖a + p + (8 : ℝ) • u‖ ≤ D + ‖u‖ := by
  calc
    _ = ‖a - w + (w + p + (8 : ℝ) • u)‖ := by
      rw [← add_assoc, ← add_assoc, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans
      (add_le_add hcross (hs.trans (by linarith only [norm_nonneg u])))

theorem Sections.full_residual {b v : Pair X Y} (sol : Sections F b v) (hc : UnitCross F) :
    ‖F.field v + (8 : ℝ) • (v - b)‖ ≤ 2 * ‖v - b‖ := by
  have hx := part_bound (hc.x v.fst v.snd b.snd) sol.x
  have hy := part_bound (hc.y v.fst b.fst v.snd) sol.y
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖F.w v.fst v.snd + F.p.grad v.fst + (8 : ℝ) • (v.fst - b.fst)‖ ^ 2 +
    ‖F.e v.fst v.snd + F.q.grad v.snd + (8 : ℝ) • (v.snd - b.snd)‖ ^ 2 ≤
    2 ^ 2 * (‖v.fst - b.fst‖ ^ 2 + ‖v.snd - b.snd‖ ^ 2)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2, pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (‖v.fst - b.fst‖ - ‖v.snd - b.snd‖)]

private theorem correction_estimate {b a v z f : X}
    (hm : ‖v - z‖ ^ 2 ≤ ⟪f, v - z⟫)
    (hr : ‖f + (8 : ℝ) • (v - b)‖ ≤ 2 * ‖v - b‖)
    (hu : a = b - (1 / 8 : ℝ) • f) :
    ‖a - z‖ ^ 2 ≤ 7 / 8 * ‖b - z‖ ^ 2 := by
  have he : (8 : ℝ) • (b - a) = f := by
    rw [hu, sub_sub_cancel, smul_smul]
    norm_num
  have h1 := update_identity he z
  have h2 := update_identity he v
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [← he, ← smul_add, add_comm (b - a), sub_add_sub_cancel, smul_sq,
    norm_sub_rev v a, norm_sub_rev v b] at h3
  have h4 : ‖b - z‖ ≤ ‖b - v‖ + ‖v - z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (b - v) (v - z)
  simp only [inner_sub_right] at h1 h2 hm
  linarith only [hm, h1, h2, h3, pow_le_pow_left₀ (norm_nonneg _) h4 2,
    sq_nonneg (‖b - v‖ - ‖v - z‖), sq_nonneg ‖b - v‖]

/-- A single correction using one full evaluation after the two section solves. -/
theorem Sections.correction {b a v : Pair X Y} (sol : Sections F b v) (hc : UnitCross F)
    (hu : a = b - (1 / 8 : ℝ) • F.field v) :
    ‖a - F.saddle‖ ^ 2 ≤ 7 / 8 * ‖b - F.saddle‖ ^ 2 := by
  have hm := F.strong v F.saddle
  rw [F.field_saddle, sub_zero] at hm
  exact correction_estimate hm (sol.full_residual hc) hu

/-- Small-coupling contraction from twelve independently certified pairs of section solves. -/
theorem base_contraction (hc : UnitCross F) (b : ℕ → Pair X Y)
    (steps : ∀ j < 12, ∃ v, Sections F (b j) v ∧
      b (j + 1) = b j - (1 / 8 : ℝ) • F.field v) :
    ‖b 12 - F.saddle‖ ≤ ‖b 0 - F.saddle‖ / 2 := by
  have aux (k : ℕ) (hk : k ≤ 12) :
      ‖b k - F.saddle‖ ^ 2 ≤ (7 / 8 : ℝ) ^ k * ‖b 0 - F.saddle‖ ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨v, sol, hu⟩ := steps k hk
      rw [pow_succ' (7 / 8 : ℝ) k, mul_assoc]
      exact (sol.correction hc hu).trans
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by norm_num))
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  have hp : (7 / 8 : ℝ) ^ 12 ≤ 1 / 4 := by norm_num
  linarith only [aux 12 le_rfl, mul_le_mul_of_nonneg_right hp (sq_nonneg ‖b 0 - F.saddle‖)]

/-! ## One or two convex remainders in §5 -/

/-- The zero function with no smoothness cost. -/
def zeroSmooth (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] : Smooth Y where
  val _ := 0
  grad _ := 0
  L := 0
  lower := by simp
  upper := by simp

/-- A single accelerated iteration for two functions, with just the first one explicit. -/
def SumStep (p q : Smooth Y) (B A i : ℝ) (y v y' v' : Y) : Prop :=
  ∃ h d, Mix A i h y v ∧ d = y' + p.grad h + q.grad y' ∧
    ‖d + B • (y' - h)‖ ≤ B / 16 * ‖y' - h‖ ∧ (2 * B) • (v - v') = i • d

/-- Contraction for the sum of two remainders, via the outer estimate with a fixed
zero first coordinate. Only the first remainder has a restriction on smoothness. -/
theorem sum_contraction (p q : Smooth Y) (ys : Y) (hs : ys + q.grad ys = -p.grad ys)
    (y v : ℕ → Y) (hv : v 0 = y 0) (hB : 0 < B) (hp : p.L ≤ B / 64)
    (hk : 4 * Real.sqrt B ≤ (k : ℝ))
    (steps : ∀ j < k, SumStep p q B (mass (j + 1)) (j + 1 : ℝ)
      (y j) (v j) (y (j + 1)) (v (j + 1))) :
    ‖y k - ys‖ ≤ ‖y 0 - ys‖ / 2 := by
  let G : Problem Y Y := {
    p := zeroSmooth Y
    q := p
    H := fun x b ↦ ‖b‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 + q.val b
    w := fun x _ ↦ x
    e := fun _ b ↦ b + q.grad b
    xs := 0
    ys := ys
    upperX := by
      intro x b a
      linarith only [quadratic a x]
    lowerY := by
      intro x b a
      rw [inner_add_left]
      linarith only [quadratic a b, q.lower b a]
    statX := by simp [zeroSmooth]
    statY := hs }
  let u : ℕ → State Y Y := fun j ↦ ⟨0, 0, y j, 0, v j⟩
  have run : Run G B u k := by
    intro j hj
    obtain ⟨b, f, hm, hf, hr, hu⟩ := steps j hj
    refine ⟨b, 0, b, 0, f, ?_⟩
    constructor
    · simp [Mix, u]
    · exact hm
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, hp⟩
    · simp [G, u, zeroSmooth]
    · rw [hf]
      change _ = y (j + 1) + q.grad (y (j + 1)) + p.grad b
      rw [add_right_comm]
    · simp [u]
    · exact hu
    · have hA : 0 ≤ mass (j + 1) := by unfold mass; positivity
      have hh := pow_le_pow_left₀ (norm_nonneg _) hr 2
      simp [Residual, u]
      linarith only [mul_le_mul_of_nonneg_left hh hA]
  have hc := run.contraction hB rfl hv hk
  simpa [errorSq, u, G, Real.sqrt_sq (norm_nonneg _)] using hc

/-- If only the explicit remainder is present, the linear inner equation is exact. -/
theorem single_step (p : Smooth Y) (hB : 0 < B) {y v y' v' b : Y}
    (hm : Mix A i b y v)
    (hy : y' = (1 + B)⁻¹ • (B • b - p.grad b))
    (hv : (2 * B) • (v - v') = i • (y' + p.grad b)) :
    SumStep p (zeroSmooth Y) B A i y v y' v' := by
  have he : (1 + B) • y' = B • b - p.grad b := by
    rw [hy, smul_inv_smul₀ (by positivity)]
  rw [add_smul, one_smul] at he
  have hh : y' + p.grad b + B • (y' - b) = 0 := by
    rw [smul_sub, ← add_sub_assoc, add_right_comm, he, sub_add_cancel, sub_self]
  refine ⟨b, y' + p.grad b, hm, ?_, ?_, hv⟩
  · simp [zeroSmooth]
  · rw [hh, norm_zero]
    positivity

/-- Explicit iteration for one remainder. It evaluates the gradient once per step. -/
def singleIterate (p : Smooth Y) (B : ℝ) (init : Y) : ℕ → Y × Y
  | 0 => (init, init)
  | j + 1 =>
    let u := singleIterate p B init j
    let i := (j + 1 : ℝ)
    let A := mass (j + 1)
    let b := A⁻¹ • ((A - i) • u.1 + i • u.2)
    let g := p.grad b
    let y := (1 + B)⁻¹ • (B • b - g)
    (y, u.2 - (2 * B)⁻¹ • (i • (y + g)))

/-- The concrete single-remainder iteration contracts without an inner-solve hypothesis. -/
theorem single_contraction (p : Smooth Y) (init ys : Y) (hs : ys = -p.grad ys)
    (hB : 0 < B) (hp : p.L ≤ B / 64) (hk : 4 * Real.sqrt B ≤ (k : ℝ)) :
    ‖(singleIterate p B init k).1 - ys‖ ≤ ‖init - ys‖ / 2 := by
  let u := singleIterate p B init
  refine sum_contraction p (zeroSmooth Y) ys (by simpa [zeroSmooth] using hs)
    (fun j ↦ (u j).1) (fun j ↦ (u j).2) rfl hB hp hk ?_
  intro j hj
  let i := (j + 1 : ℝ)
  let A := mass (j + 1)
  let b := A⁻¹ • ((A - i) • (u j).1 + i • (u j).2)
  have hA : 0 < A := by
    simp only [A, mass, Nat.cast_succ]
    positivity
  have hm : Mix A i b (u j).1 (u j).2 := by
    unfold Mix b
    rw [smul_inv_smul₀ hA.ne']
  apply single_step p hB hm rfl
  change (2 * B) • ((u j).2 - ((u j).2 -
    (2 * B)⁻¹ • (i • ((u (j + 1)).1 + p.grad b)))) = _
  rw [sub_sub_cancel, smul_inv_smul₀ (by positivity)]
  rfl

end Saddle.Energy

