import Saddle.QuadraticWitness
import Saddle.FullField

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace


open Saddle.Comparison
variable {a b c ε C : ℝ}

/-- The extra factor two makes the scale at ε=1/2 at least one. -/
def factor (a b c ε : ℝ) :=
  if 4 ≤ max (max a b) c then 2*log (1/ε) else 1

theorem log_half (he : 0 < ε) (he' : ε ≤ 1/2) : 1 ≤ 2*log (1/ε) := by
  rw [one_div,log_inv];linarith [Real.log_le_sub_one_of_pos he]

theorem factor_bounds (a b c : ℝ) (he : 0 < ε) (he' : ε ≤ 1/2) :
    1 ≤ factor a b c ε ∧ factor a b c ε ≤ 2*log (1/ε) := by
  unfold factor;split <;> exact ⟨by first | exact le_rfl | exact log_half he he',
    by first | exact le_rfl | exact log_half he he'⟩

theorem simple_rate (hb : 1 ≤ b) (hab : b ≤ a) (hc : 0 ≤ c)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ T, Witness a b c ε T ∧ max (√a) c * factor a b c ε ≤ 64*((T:ℝ)+1) := by
  have ha := hb.trans hab
  unfold factor;split
  next h =>
    rw [max_eq_left hab] at h
    rcases le_total (√a) c with h'|h'
    · have hp : 0 < c := (sqrt_pos.2 (by linarith)).trans_le h'
      refine ⟨_,(Quad.bil hp he he').relax ha hb le_rfl,?_⟩
      rw [max_eq_right h']
      linarith [Quadratic.bilinear_budget hp he he',Nat.cast_nonneg (α:=ℝ)
        (Quadratic.budget (Quadratic.bilinear c) ε)]
    · have hd : 4 ≤ a := by
        rcases le_max_iff.mp h with hl|hr
        · exact hl
        · nlinarith [sq_sqrt (show 0 ≤ a by linarith)]
      refine ⟨_,(Quad.single hd he he').relax le_rfl hb hc,?_⟩
      rw [max_eq_left h']
      linarith [Quadratic.diagonal_budget hd he he']
  next h =>
    refine ⟨0,(Quad.unit he he').relax ha hb hc,?_⟩
    rw [mul_one];push Not at h
    obtain ⟨h',hc'⟩ := max_lt_iff.mp h
    apply max_le
    · apply (sqrt_le_iff).mpr;norm_num;linarith [(max_lt_iff.mp h').1]
    · norm_num;linarith

def K (C : ℝ) := 1 + √(16*(3*C)) + √(4*(40000*(100*C))/(3*C)) +
  √(8*(40000*(100*C))*(3*C))

theorem mixed_rate (hC : Bounds C) (hb : 1 ≤ b) (hab : b ≤ a) (hc : 0 ≤ c)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ T, Witness a b c ε T ∧ √(c * √(a*b)) * factor a b c ε ≤ (K C)*64*((T:ℝ)+1) := by
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hC.one
  have hf : 0 ≤ factor a b c ε := zero_le_one.trans (factor_bounds a b c he he').1
  let A := 40000*(100*C)
  let B := 3*C
  have hai : 0 < A := by unfold A;positivity
  have hbi : 0 < B := by unfold B;positivity
  have hk : K C = 1+√(16*B)+√(4*A/B)+√(8*A*B) := rfl
  have hp' : 0 ≤ K C := by rw [hk];positivity
  have hsimple (h : √(c * √(a*b)) ≤ K C * max (√a) c) :
      ∃ T, Witness a b c ε T ∧ √(c * √(a*b)) * factor a b c ε ≤ (K C)*64*((T:ℝ)+1) := by
    obtain ⟨T,hw,ht⟩ := simple_rate hb hab hc he he'
    refine ⟨T,hw,(mul_le_mul_of_nonneg_right h hf).trans ?_⟩
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hp'
  rcases tune (by linarith : 0 < b) hab hc hai hbi with h|h|⟨n,r,θ,hn,hr,hθ,hθ',ha,hb',hc',h⟩
  · apply hsimple
    apply (sqrt_le_sqrt h).trans
    rw [sqrt_mul (by positivity)]
    exact mul_le_mul (by rw [hk];linarith [sqrt_nonneg (4*A/B),sqrt_nonneg (8*A*B)])
      (le_max_left _ _) (sqrt_nonneg _) hp'
  · apply hsimple
    apply (sqrt_le_sqrt h).trans
    rw [sqrt_mul (by positivity),sqrt_sq hc]
    exact mul_le_mul (by rw [hk];linarith [sqrt_nonneg (16*B),sqrt_nonneg (8*A*B)])
      (le_max_right _ _) hc hp'
  · have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn
    have hw := (nonlinear hC hn' hr hθ hθ' he he').relax
      (show A*((n:ℝ)*θ)*r^2 ≤ a by rwa [← mul_assoc])
      (show A*((n:ℝ)/θ)*r^2 ≤ b by rwa [← mul_div_assoc,div_mul_eq_mul_div]) hc'
    refine ⟨_,hw,?_⟩
    have hm : √(c*√(a*b)) ≤ K C*((n:ℝ)*r) := by
      apply (sqrt_le_sqrt h).trans
      rw [sqrt_mul (by positivity),sqrt_sq (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (by rw [hk];linarith [sqrt_nonneg (16*B),sqrt_nonneg (4*A/B)]) (by positivity)
    apply (mul_le_mul hm (factor_bounds a b c he he').2 hf (by positivity)).trans
    rw [mul_assoc,mul_assoc (K C) 64]
    apply mul_le_mul_of_nonneg_left _ hp'
    linarith [Chain.budget_lower hn' he he' r,Nat.cast_nonneg (α:=ℝ) (Chain.budget n ε r)]

theorem ordered_rate (hC : Bounds C) (hb : 1 ≤ b) (hab : b ≤ a) (hc : 0 ≤ c)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ T, Witness a b c ε T ∧ full a b c * factor a b c ε ≤
        (128+64*K C)*((T:ℝ)+1) := by
  obtain ⟨T,hw,ht⟩ := simple_rate hb hab hc he he'
  obtain ⟨S,hv,hs⟩ := mixed_rate hC hb hab hc he he'
  let M := max (√a) c
  have hm : 0 ≤ M := hc.trans (le_max_right _ _)
  have h : full a b c ≤ 2*M + √(c*√(a*b)) := by
    have ha : 0 ≤ a := by linarith
    have hx : a ≤ M^2 := by
      exact (sq_sqrt ha).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_left _ _) 2)
    have hy : c^2 ≤ M^2 := pow_le_pow_left₀ hc (le_max_right _ _) 2
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,sq_sqrt (by positivity)]
    nlinarith only [hx,hy,hab,sq_nonneg M,mul_nonneg hm (sqrt_nonneg (c*√(a*b)))]
  have hd : Witness a b c ε (max T S) := by
    rcases le_total T S with hr|hr
    · rwa [max_eq_right hr]
    · rwa [max_eq_left hr]
  refine ⟨_,hd,(mul_le_mul_of_nonneg_right h
    (zero_le_one.trans (factor_bounds a b c he he').1)).trans ?_⟩
  have hT : (T:ℝ) ≤ max T S := by exact_mod_cast le_max_left T S
  have hS : (S:ℝ) ≤ max T S := by exact_mod_cast le_max_right T S
  have hk : 0 ≤ K C := by unfold K;positivity
  change M*_ ≤ _ at ht
  linarith only [ht,hs,hT,mul_le_mul_of_nonneg_left hS hk]

theorem rate : ∃ L : ℝ, 0 < L ∧ ∀ a b c ε : ℝ,
    1 ≤ a → 1 ≤ b → 0 ≤ c → 0 < ε → ε ≤ 1/2 →
    ∃ T, Witness a b c ε T ∧ full a b c * factor a b c ε ≤ L*((T:ℝ)+1) := by
  obtain ⟨C,hC⟩ := exists_bounds
  refine ⟨128+64*K C,by unfold K;positivity,?_⟩
  intro a b c ε ha hb hc he he'
  rcases le_total b a with h|h
  · exact ordered_rate hC hb h hc he he'
  · obtain ⟨T,hw,ht⟩ := ordered_rate hC ha h hc he he'
    refine ⟨T,hw.swap,?_⟩
    unfold full factor at *
    rwa [add_comm a b,mul_comm a b,max_comm a b]

end Saddle.Hard
