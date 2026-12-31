import Saddle.WLMixed
import Saddle.WLQuad
import Saddle.WLDiag

/-! Selection among the fixed-radius Euclidean hard families. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real Saddle.Oracle

private theorem wl_simple (B : Shape) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ T : ℕ, HasRadius B ε T ∧
      max (√(scaleD B)) (zval B) * multiplier B ε ≤ 64*((T:ℝ)+1) := by
  obtain ⟨_,_,_,hd,_⟩ := basic B
  by_cases h : 4 ≤ max (scaleD B) (zval B)
  · have hf : multiplier B ε = 2*log (1/ε) := if_pos h
    rw [hf]
    rcases le_total (√(scaleD B)) (zval B) with hl|hl
    · have hp : 0 < zval B := (sqrt_pos.2 (by linarith)).trans_le hl
      refine ⟨_,wl_cross B hp he hu,?_⟩
      rw [max_eq_right hl]
      linarith only [Quadratic.bilinear_budget hp he hu, Nat.cast_nonneg (α:=ℝ)
        (Quadratic.budget (Quadratic.bilinear (zval B)) ε)]
    · have hD : 4 ≤ scaleD B := by
        rcases le_max_iff.mp h with h₁|h₂
        · exact h₁
        · nlinarith [sq_sqrt (show 0 ≤ scaleD B by linarith)]
      refine ⟨_,wl_diag B hD he hu,?_⟩
      rw [max_eq_left hl]
      linarith only [Quadratic.diagonal_budget hD he hu]
  · have hf : multiplier B ε = 1 := if_neg h
    refine ⟨0,wl_unit B he hu,?_⟩
    rw [hf,mul_one]
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    apply max_le
    · apply (sqrt_le_iff).mpr
      norm_num
      linarith
    · norm_num
      linarith

private theorem wl_sum (B : Shape) :
    let M := max (√(scaleD B)) (zval B)
    max (scaleD B) (zval B ^ 2) ≤ M^2 ∧
      Full.complexity B ≤ 2*M + √(zval B * √(xval B*yval B)) := by
  intro M
  obtain ⟨_,_,hc,hd,_⟩ := basic B
  have hm : 0 ≤ M := hc.trans (le_max_right _ _)
  have hx : scaleD B ≤ M^2 := by
    exact (sq_sqrt (show 0 ≤ scaleD B by linarith)).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_left _ _) 2)
  have hy : zval B ^ 2 ≤ M^2 := pow_le_pow_left₀ hc (le_max_right _ _) 2
  refine ⟨max_le hx hy, sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  change xval B+yval B+zval B*√(xval B*yval B)+zval B^2 ≤ _
  rw [add_sq,sq_sqrt (by positivity)]
  nlinarith only [hx,hy,show xval B ≤ scaleD B from le_max_left _ _,
    show yval B ≤ scaleD B from le_max_right _ _,sq_nonneg M,
    mul_nonneg hm (sqrt_nonneg (zval B*√(xval B*yval B)))]

/-- For each parameter regime, one fixed-radius law pays for the full rate.
The selected dimension and radius do not depend on the algorithm. -/
theorem wl_rate : ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    ∃ T : ℕ, HasRadius B ε T ∧ Full.complexity B * multiplier B ε ≤ K * ((T : ℝ)+1) := by
  obtain ⟨K,hK,hmix⟩ := wl_mixed
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨128+64*K,by positivity,?_⟩
  intro B ε he hu
  let M := max (√(scaleD B)) (zval B)
  let W := √(zval B * √(xval B*yval B))
  have hm : 0 ≤ M := (sqrt_nonneg _).trans (le_max_left _ _)
  obtain ⟨hf,hu'⟩ : 1 ≤ multiplier B ε ∧ multiplier B ε ≤ 2*log (1/ε) :=
    factor_bounds _ _ _ he hu
  obtain ⟨T,ht,ht'⟩ := wl_simple B he hu
  change M * _ ≤ _ at ht'
  have hfull : Full.complexity B * multiplier B ε ≤ (2*M + W)*multiplier B ε :=
    mul_le_mul_of_nonneg_right (wl_sum B).2 (zero_le_one.trans hf)
  rcases hmix B ε he hu with h|⟨S,hs',hs⟩
  · have hw : W ≤ K*M := by
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow]
      exact h.trans (mul_le_mul_of_nonneg_left (wl_sum B).1 (sq_nonneg _))
    refine ⟨T,ht,hfull.trans ?_⟩
    linarith only [ht',mul_le_mul_of_nonneg_right hw (zero_le_one.trans hf),
      mul_le_mul_of_nonneg_left ht' hk.le]
  · have hd : HasRadius B ε (max T S) := by
      rcases le_total T S with hr|hr
      · rwa [max_eq_right hr]
      · rwa [max_eq_left hr]
    refine ⟨_,hd,hfull.trans ?_⟩
    have hT : (T:ℝ) ≤ max T S := by exact_mod_cast le_max_left T S
    have hS : (S:ℝ) ≤ max T S := by exact_mod_cast le_max_right T S
    have hW : W * multiplier B ε ≤ 2*K*((S:ℝ)+1) := by
      apply (mul_le_mul_of_nonneg_left hu' (show 0 ≤ W from sqrt_nonneg _)).trans
      change W * _ ≤ _ at hs'
      linarith only [hs']
    linarith only [ht',hW,hT,mul_le_mul_of_nonneg_left hS hk.le,
      mul_nonneg hk.le (Nat.cast_nonneg (α:=ℝ) S),hk]

end Saddle.Hard.Sample

