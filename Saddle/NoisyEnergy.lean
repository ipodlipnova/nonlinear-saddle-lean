import Saddle.Energy

/-!
# Appendix D.2: pathwise outer step with inexact models

The residual and the iterate are those of the deterministic scheme. The saddle
subgradients can differ from the oracle's selections. Only the two terms
tested against the previous state will be averaged by conditional centering.
-/

noncomputable section
namespace Saddle.Noisy
open scoped RealInnerProductSpace
open Saddle.Energy (State Mix Residual mass)

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Global lower support with an inexact upper quadratic at the same selection. -/
structure Model (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  val : V → ℝ
  grad : V → V
  L : ℝ
  δ : ℝ
  lower : ∀ a b, val a + ⟪grad a, b - a⟫ ≤ val b
  upper : ∀ a b, val b ≤ val a + ⟪grad a, b - a⟫ + L / 2 * ‖b - a‖ ^ 2 + δ

/-- First-order hypotheses for the two sections, with stationarity at the saddle. -/
structure Problem (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  p : Model X
  q : Model Y
  H : X → Y → ℝ
  w : X → Y → X
  e : X → Y → Y
  xs : X
  ys : Y
  upperX : ∀ x y a, H a y ≤ H x y - ⟪w x y, a - x⟫ - ‖a - x‖ ^ 2 / 2
  lowerY : ∀ x y b, H x y + ⟪e x y, b - y⟫ + ‖b - y‖ ^ 2 / 2 ≤ H x b
  statX : ∀ a, p.val xs - ⟪w xs ys, a - xs⟫ ≤ p.val a
  statY : ∀ b, q.val ys - ⟪e xs ys, b - ys⟫ ≤ q.val b

variable (F : Problem X Y)

/-- The sum `g(y) - R(x,y)`. -/
def Problem.K (x : X) (y : Y) : ℝ := F.H x y + F.q.val y

/-- The Bregman remainder of `p` at the saddle. -/
def Problem.D (b : X) : ℝ :=
  F.p.val b - F.p.val F.xs + ⟪F.w F.xs F.ys, b - F.xs⟫

/-- The potential term multiplied by the triangular weight in §4. -/
def gap (t : State X Y) : ℝ :=
  ⟪F.w t.x t.y, t.x - F.xs⟫ + F.K t.x t.y - F.K F.xs F.ys + F.D t.b

/-- The potential including the two quadratic terms. -/
def energy (B A : ℝ) (t : State X Y) : ℝ :=
  A * gap F t + B / 2 * ‖t.u - F.xs‖ ^ 2 + B * ‖t.v - F.ys‖ ^ 2

/-- Both gradients explicit. The vectors `a` and `b` are additive errors. -/
structure Step (B A i : ℝ) (s t : State X Y) (h : Y) (ξ r : X) (d : Y) (a : X)
    (b : Y) : Prop where
  bar : Mix A i t.b s.b t.x
  center : Mix A i h s.y s.v
  pEval : Mix A i ξ s.b s.u
  pL : F.p.L ≤ B / 64
  qL : F.q.L ≤ B / 64
  rEq : r = A • F.w t.x t.y - (A - i) • F.w s.x s.y + i • (F.p.grad ξ + a)
  dEq : d = F.e t.x t.y + F.q.grad h + b
  uEq : B • (s.u - t.u) = r
  vEq : (2 * B) • (s.v - t.v) = i • d
  residual : Residual B A r (t.x - s.u) d (t.y - h)

variable {F} {B A i : ℝ} {s t : State X Y} {h : Y} {ξ r a : X} {d b : Y}

private theorem mix_inner {a b x : X} (m : Mix A i b a x) (v : X) :
    A * ⟪v, b⟫ = (A - i) * ⟪v, a⟫ + i * ⟪v, x⟫ := by
  unfold Mix at m
  simpa only [real_inner_smul_right, inner_add_right] using
    congrArg (fun z ↦ ⟪v, z⟫) m

private theorem smul_sq (c : ℝ) (z : X) : ‖c • z‖ ^ 2 = c ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Coercivity for both the current witness and the unaveraged second coordinate. -/
theorem gap_lower (F : Problem X Y) (t : State X Y) :
    (‖t.x - F.xs‖ ^ 2 + ‖t.y - F.ys‖ ^ 2) / 2 ≤ gap F t := by
  have hx := F.upperX t.x t.y F.xs
  rw [norm_sub_rev F.xs t.x, ← neg_sub t.x F.xs, inner_neg_right] at hx
  have hy := F.lowerY F.xs F.ys t.y
  unfold gap Problem.D Problem.K
  linarith only [hx, hy, F.statX t.b, F.statY t.y]

private theorem previous (F : Problem X Y) (s : State X Y) (x : X) :
    ⟪F.w s.x s.y, x - F.xs⟫ + F.K x s.y - F.K F.xs F.ys + F.D s.b ≤ gap F s := by
  have hx := F.upperX s.x s.y x
  unfold gap Problem.K
  simp only [inner_sub_right] at hx ⊢
  linarith only [hx, sq_nonneg ‖x - s.x‖]

private theorem at_saddle (F : Problem X Y) (x : X) :
    F.K x F.ys - F.K F.xs F.ys ≤ -⟪F.w F.xs F.ys, x - F.xs⟫ - ‖x - F.xs‖ ^ 2 / 2 := by
  have hx := F.upperX F.xs F.ys x
  unfold Problem.K
  linarith only [hx]

private theorem p_error (st : Step F B A i s t h ξ r d a b)
    (hB : 0 < B) (hA : 0 < A) (hi2 : i ^ 2 ≤ 2 * A) :
    A * (F.p.L / 2 * ‖t.b - ξ‖ ^ 2) ≤ B / 64 * ‖t.x - s.u‖ ^ 2 := by
  have hm := st.pEval
  have hl := st.pL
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
theorem Step.p_model (st : Step F B A i s t h ξ r d a b) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    A * F.D t.b - (A - i) * F.D s.b ≤
      i * ⟪F.p.grad ξ + F.w F.xs F.ys, t.x - F.xs⟫ + B / 64 * ‖t.x - s.u‖ ^ 2 +
      A * F.p.δ := by
  have up := F.p.upper ξ t.b
  have lo := F.p.lower ξ s.b
  have ls := F.p.lower ξ F.xs
  unfold Problem.D
  simp only [inner_add_left, inner_sub_right] at up lo ls ⊢
  linarith only [mix_inner st.bar (F.p.grad ξ), mix_inner st.bar (F.w F.xs F.ys),
    mul_le_mul_of_nonneg_left up hA.le, mul_le_mul_of_nonneg_left lo hAi,
    mul_le_mul_of_nonneg_left ls hi, p_error st hB hA hi2]

private theorem y_support (st : Step F B A i s t h ξ r d a b) (z : Y) :
    F.K t.x t.y - F.K t.x z ≤
      ⟪d - b, t.y - z⟫ + B / 128 * ‖t.y - h‖ ^ 2 + F.q.δ := by
  have he : F.q.L / 2 * ‖t.y - h‖ ^ 2 ≤ B / 128 * ‖t.y - h‖ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right st.qL (sq_nonneg ‖t.y - h‖)]
  have low := F.lowerY t.x t.y z
  have up := F.q.upper h t.y
  have lo := F.q.lower h z
  unfold Problem.K
  rw [st.dEq, add_sub_cancel_right]
  simp only [inner_add_left, inner_sub_right] at low up lo ⊢
  linarith only [he, low, up, lo, sq_nonneg ‖z - t.y‖]

/-- Combine the two comparison points without any independence assumption. -/
theorem Step.y_model (st : Step F B A i s t h ξ r d a b) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) :
    A * F.K t.x t.y - (A - i) * F.K t.x s.y - i * F.K t.x F.ys ≤
      A * ⟪d - b, t.y - h⟫ + i * ⟪d - b, s.v - F.ys⟫ +
      A * (B / 128 * ‖t.y - h‖ ^ 2 + F.q.δ) := by
  have lo := y_support st s.y
  have ls := y_support st F.ys
  simp only [inner_sub_right] at lo ls ⊢
  linarith only [mix_inner st.center (d - b), mul_le_mul_of_nonneg_left lo hAi,
    mul_le_mul_of_nonneg_left ls hi]

/-- Model errors and all four noise terms enter before the metric residual is used. -/
theorem Step.gap_change (st : Step F B A i s t h ξ r d a b) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    A * gap F t - (A - i) * gap F s + i / 2 * ‖t.x - F.xs‖ ^ 2 ≤
      ⟪r, t.x - F.xs⟫ + A * ⟪d, t.y - h⟫ + i * ⟪d, s.v - F.ys⟫ +
      B / 64 * ‖t.x - s.u‖ ^ 2 + A * (B / 128 * ‖t.y - h‖ ^ 2) +
      A * (F.p.δ + F.q.δ) - i * ⟪a, t.x - s.u⟫ - A * ⟪b, t.y - h⟫ -
      i * ⟪a, s.u - F.xs⟫ - i * ⟪b, s.v - F.ys⟫ := by
  have hp := st.p_model hB hA hi hAi hi2
  have hq := st.y_model hi hAi
  rw [inner_add_left] at hp
  rw [inner_sub_left, inner_sub_left] at hq
  have ha : ⟪a, t.x - F.xs⟫ = ⟪a, t.x - s.u⟫ + ⟪a, s.u - F.xs⟫ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  rw [st.rEq, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, inner_add_left, gap]
  linarith only [hp, hq, congrArg (fun z ↦ i * z) ha,
    mul_le_mul_of_nonneg_left (at_saddle F t.x) hi,
    mul_le_mul_of_nonneg_left (previous F s t.x) hAi]

private theorem update_identity {a b : X} (eq : B • (a - b) = r) (z : X) :
    B ^ 2 * (‖b - z‖ ^ 2 - ‖a - z‖ ^ 2) = ‖r‖ ^ 2 - 2 * B * ⟪r, a - z⟫ := by
  have he : B • (b - z) = B • (a - z) - r := by
    rw [← eq, ← smul_sub, sub_sub_sub_cancel_left]
  rw [mul_sub, ← smul_sq, he, norm_sub_sq_real, smul_sq, real_inner_smul_left,
    real_inner_comm r]
  ring

/-- The two squared update terms, before invoking the relative residual guarantee. -/
theorem Step.before_residual (st : Step F B A i s t h ξ r d a b) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    2 * B * (energy F B A t - energy F B (A - i) s + i / 2 * ‖t.x - F.xs‖ ^ 2) ≤
      2 * B * ⟪r, t.x - s.u⟫ + ‖r‖ ^ 2 + 2 * A * B * ⟪d, t.y - h⟫ + A * ‖d‖ ^ 2 +
      B ^ 2 / 32 * ‖t.x - s.u‖ ^ 2 + A * B ^ 2 / 64 * ‖t.y - h‖ ^ 2 +
      2 * B * (A * (F.p.δ + F.q.δ) - i * ⟪a, t.x - s.u⟫ - A * ⟪b, t.y - h⟫ -
        i * ⟪a, s.u - F.xs⟫ - i * ⟪b, s.v - F.ys⟫) := by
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


private theorem noise_cross (j B : ℝ) (e x : X) :
    -2 * B * j * ⟪e, x⟫ ≤ 4 * j ^ 2 * ‖e‖ ^ 2 + B ^ 2 / 4 * ‖x‖ ^ 2 := by
  have h := sq_nonneg ‖(4 * j) • e + B • x‖
  rw [norm_add_sq_real, smul_sq, smul_sq, real_inner_smul_left, real_inner_smul_right] at h
  linarith only [h]

/-- The iterate depends on the current two errors. Absorb the corresponding
inner products pointwise, without conditioning on the iterate. -/
theorem Step.energy_drop (st : Step F B A i s t h ξ r d a b) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    energy F B A t - energy F B (A - i) s + i / 2 * ‖t.x - F.xs‖ ^ 2 ≤
      A * ((4 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) / B + F.p.δ + F.q.δ) -
      i * ⟪a, s.u - F.xs⟫ - i * ⟪b, s.v - F.ys⟫ := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * B by positivity)
  have hy : 0 ≤ A * B ^ 2 * ‖t.y - h‖ ^ 2 := by positivity
  have hx : 0 ≤ B ^ 2 * ‖t.x - s.u‖ ^ 2 := by positivity
  have hc : B * ((4 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) / B) =
      4 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by field_simp
  linarith only [st.before_residual hB hA hi hAi hi2, st.residual.expanded, hy, hx,
    noise_cross i B a (t.x - s.u), mul_le_mul_of_nonneg_right hi2 (sq_nonneg ‖a‖),
    mul_le_mul_of_nonneg_left (noise_cross 1 B b (t.y - h)) hA.le,
    congrArg (fun z ↦ A * z) hc]

/-- The energy plus the squared error of the running average telescopes directly. -/
def augmented (F : Problem X Y) (B A : ℝ) (s : State X Y) : ℝ :=
  energy F B A s + A / 2 * ‖s.b - F.xs‖ ^ 2

theorem Step.augmented_le (st : Step F B A i s t h ξ r d a b) (hB : 0 < B)
    (hA : 0 < A) (hi : 0 ≤ i) (hAi : 0 ≤ A - i) (hi2 : i ^ 2 ≤ 2 * A) :
    augmented F B A t ≤ augmented F B (A - i) s +
      A * ((4 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) / B + F.p.δ + F.q.δ) -
      i * ⟪a, s.u - F.xs⟫ - i * ⟪b, s.v - F.ys⟫ := by
  unfold augmented
  linarith only [st.energy_drop hB hA hi hAi hi2, st.bar.norm_sq hi hAi F.xs]

/-- Squared Euclidean error of the output pair `(b, y)` after normalization. -/
def errorSq (F : Problem X Y) (s : State X Y) : ℝ :=
  ‖s.b - F.xs‖ ^ 2 + ‖s.y - F.ys‖ ^ 2

/-- Simultaneous control of the output and all predictable factors. -/
theorem augmented_lower (F : Problem X Y) (s : State X Y) (hA : 0 ≤ A) :
    A / 2 * errorSq F s + B / 2 * ‖s.u - F.xs‖ ^ 2 + B * ‖s.v - F.ys‖ ^ 2 ≤
    augmented F B A s := by
  unfold augmented energy errorSq
  linarith only [mul_le_mul_of_nonneg_left (gap_lower F s) hA,
    mul_nonneg hA (sq_nonneg ‖s.x - F.xs‖)]

end Saddle.Noisy
