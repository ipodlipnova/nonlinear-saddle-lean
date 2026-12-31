import Saddle.Budgets

/-! Equivalent full and component bounds in the same normalization.
    These numerical lemmas make no oracle or information-theoretic assumptions. -/
noncomputable section
namespace Saddle.Comparison
open Real Saddle.Budgets
def full (a b c : ℝ) : ℝ := √(a+b+c*√(a*b)+c^2)
variable {a b X Y c : ℝ}

theorem mixed (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) :
    c * √(X*Y) ≤ c * √((1+X)*(1+Y)) ∧
    c * √((1+X)*(1+Y)) ≤ c * √(X*Y) + (1+X+Y+c^2)/2 := by
  constructor
  · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hc
  · have hh : √((1+X)*(1+Y)) ≤ √(X*Y) + √(1+X+Y) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by positivity), add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      linarith only [mul_nonneg (sqrt_nonneg (X*Y)) (sqrt_nonneg (1+X+Y))]
    have he := sq_nonneg (c-√(1+X+Y))
    rw [sub_sq, sq_sqrt (by positivity)] at he
    linarith only [mul_le_mul_of_nonneg_left hh hc, he]

theorem equivalent (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) :
    full (1+X) (1+Y) c ≤ 2 * target X Y c ∧
    target X Y c ≤ 4 * full (1+X) (1+Y) c := by
  obtain ⟨hl,hu⟩ := mixed hX hY hc
  unfold full target
  have hm : 0 ≤ max X Y := le_max_of_le_left hX
  have hx := le_max_left X Y
  have hy := le_max_right X Y
  have hu' : max X Y ≤ X+Y := max_le (by linarith) (by linarith)
  have he := sq_sqrt (show 0 ≤ 1+X+(1+Y)+c*√((1+X)*(1+Y))+c^2 by positivity)
  have hj := sq_sqrt (show 0 ≤ c*√(X*Y) by positivity)
  have hk := sq_sqrt hm
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    have hcross : 0 ≤ √(max X Y) + c + √(c * √(X*Y)) +
        √(max X Y) * c + √(max X Y) * √(c * √(X*Y)) + c * √(c * √(X*Y)) := by
      positivity
    linarith only [he, hj, hk, hcross, hx, hy, hu, hX, hY, sq_nonneg c,
      mul_nonneg hc (sqrt_nonneg (X*Y))]
  · have h1 := mul_nonneg hc (sqrt_nonneg ((1+X)*(1+Y)))
    generalize h : √(1+X+(1+Y)+c*√((1+X)*(1+Y))+c^2) = u at *
    have hp : 0 ≤ u := h ▸ sqrt_nonneg _
    have hb : 1 ≤ u := le_of_sq_le_sq (by linarith only [he,h1,hX,hY,sq_nonneg c]) hp
    have hm' : √(max X Y) ≤ u :=
      le_of_sq_le_sq (by linarith only [hk,hu',he,h1,sq_nonneg c]) hp
    have hc' : c ≤ u := le_of_sq_le_sq (by linarith only [he,h1,hX,hY]) hp
    have hs : √(c * √(X*Y)) ≤ u :=
      le_of_sq_le_sq (by linarith only [hj,hl,he,hX,hY,sq_nonneg c]) hp
    linarith only [hb,hm',hc',hs]

theorem common (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    c ≤ full a b c ∧ full a b c ≤ √2 * (√(a*b)+c) := by
  have ha' := zero_le_one.trans ha
  have hb' := zero_le_one.trans hb
  have h := mul_nonneg hc (sqrt_nonneg (a*b))
  have h1 := le_mul_of_one_le_right ha' hb
  have h2 := le_mul_of_one_le_left hb' ha
  unfold full
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    linarith
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by norm_num), add_sq,
      sq_sqrt (by positivity)]
    linarith only [h1,h2,h,sq_nonneg c]

theorem common_original {L Lx Ly Lxy μx μy : ℝ} (hx : 0 < μx) (hy : 0 < μy)
    (hX : μx ≤ Lx) (hY : μy ≤ Ly) (hc : 0 ≤ Lxy)
    (ha : Lx ≤ L) (hb : Ly ≤ L) (hd : Lxy ≤ L) :
    full (Lx/μx) (Ly/μy) (Lxy/√(μx*μy)) ≤ 2*√2*L/√(μx*μy) := by
  apply (common ((one_le_div hx).mpr hX) ((one_le_div hy).mpr hY)
    (div_nonneg hc (sqrt_nonneg _))).2.trans
  have hprod : √(Lx*Ly) ≤ L := by
    apply le_of_sq_le_sq _ (hx.le.trans (hX.trans ha))
    rw [sq_sqrt (mul_nonneg (hx.le.trans hX) (hy.le.trans hY)), sq]
    exact mul_le_mul ha hb (hy.le.trans hY) (hx.le.trans (hX.trans ha))
  rw [div_mul_div_comm, sqrt_div (mul_nonneg (hx.le.trans hX) (hy.le.trans hY)),
    ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hprod hd) (sqrt_nonneg 2)]


/-- The example in the introduction, D = t^4. -/
theorem example_order (t : ℝ) (ht : 1 ≤ t) :
    t^3 ≤ full (t^4) (t^4) (t^2) ∧ full (t^4) (t^4) (t^2) ≤ 2*t^3 ∧
    1 + √(max (t^4-1) (t^4-1)) + t^2 ≤ 3*t^2 := by
  have ht0 : 0 ≤ t := by linarith
  have ht2 : 1 ≤ t^2 := one_le_pow₀ ht
  have ht4 : 1 ≤ t^4 := one_le_pow₀ ht
  have ht6 := pow_le_pow_right₀ ht (by decide : 4 ≤ 6)
  unfold full
  rw [← sq (t^4), Real.sqrt_sq (by positivity), max_self]
  have h := Real.sq_sqrt (show 0 ≤ t^4+t^4+t^2*t^4+(t^2)^2 by positivity)
  have hu : √(t^4 - 1) ≤ t^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg t)
    rw [sq_sqrt (by linarith)]
    linarith
  refine ⟨le_of_sq_le_sq ?_ (by positivity), le_of_sq_le_sq ?_ (by positivity), ?_⟩
  · linarith only [h,ht4]
  · linarith only [h,ht6]
  · linarith only [hu,ht2]

/-- No uniform constant times the proposed square-root coefficient controls K. -/
theorem unbounded_gap (M : ℝ) (hm : 0 ≤ M) :
    ∃ D : ℝ, 4 ≤ D ∧
      M * (1 + √(max (D-1) (D-1)) + √D) < full D D (√D) := by
  let t := 3*M + 2
  have ht : 2 ≤ t := by unfold t; linarith
  obtain ⟨hl,_,hp⟩ := example_order t (by linarith)
  refine ⟨t^4, ?_, ?_⟩
  · exact le_trans (by norm_num : (4:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) ht _)
  · rw [show √(t^4) = t^2 by rw [show t^4 = (t^2)^2 by ring, sqrt_sq (by positivity)]]
    have he : 3*M < t := by unfold t; linarith
    have ht' : 0 < t := by linarith
    linarith only [hl, mul_le_mul_of_nonneg_left hp hm,
      mul_lt_mul_of_pos_right he (show 0 < t^2 by positivity)]

end Saddle.Comparison
