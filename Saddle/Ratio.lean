import Saddle.TracePrice

/-!
Comparison after Theorem 2.3 and examples from the introduction.
The coupling example has full diagonal bounds D and coupling bounds D - 1.
-/
noncomputable section
namespace Saddle.PaperCheck
open Saddle.Comparison Real

def ratio (a b c : ℝ) := full a b c / √(a+b+c^2)
def peak (a b : ℝ) := √(1 + (1/2:ℝ) * √(a*b/(a+b)))

variable {a b c : ℝ}

theorem mixed_window (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    (√a < √(c * √(a*b)) ∧ c < √(c * √(a*b))) ↔
      (√(a/b) < c ∧ c < √(a*b)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hs : 0 < √(a*b) := by positivity
  have hx : √(a/b)*√(a*b) = a := by
    rw [← Real.sqrt_mul (by positivity),show a/b*(a*b) = a^2 by field_simp, Real.sqrt_sq ha0.le]
  have h1 : √a < √(c * √(a*b)) ↔ √(a/b) < c := by
    rw [Real.sqrt_lt_sqrt_iff ha0.le]
    have h2 : (√(a/b) * √(a*b) < c * √(a*b)) ↔ (√(a/b) < c) :=
      mul_lt_mul_iff_left₀ hs
    rw [hx] at h2
    exact h2
  rw [h1]
  by_cases h : √(a/b) < c
  · have hc' : 0 < c := lt_of_le_of_lt (sqrt_nonneg _) h
    rw [Real.lt_sqrt hc, sq, mul_lt_mul_iff_right₀ hc']
  · simp [h]

theorem ratio_eq (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    ratio a b c = √(1 + (c * √(a*b))/(a+b+c^2)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hd : 0 < a+b+c^2 := by positivity
  unfold ratio full
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  field_simp
  ring

/-- Attainment, the global upper envelope, and its order for a ≥ b ≥ 1. -/
theorem ratio_peak (hab : b ≤ a) (hb : 1 ≤ b) :
    ratio a b √(a+b) = peak a b ∧
    (∀ c : ℝ, 0 ≤ c → ratio a b c ≤ peak a b) ∧
    √(√b)/2 ≤ peak a b ∧ peak a b ≤ 2*√(√b) := by
  have ha := hb.trans hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ht : 0 < a+b := by positivity
  have hs : 0 < √(a+b) := by positivity
  have he := Real.sq_sqrt ht.le
  refine ⟨?_,?_,?_⟩
  · rw [ratio_eq ha hb hs.le,peak,Real.sqrt_div (by positivity)]
    congr 2
    field_simp
    nlinarith
  · intro c hc
    rw [ratio_eq ha hb hc,peak,Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    apply add_le_add_right
    have hd : 0 < a+b+c^2 := by positivity
    have h : 2*c*√(a+b) ≤ a+b+c^2 := by nlinarith [sq_nonneg (c-√(a+b))]
    field_simp
    linarith only [h]
  · have hlo : b / 4 ≤ a*b/(a+b) := by
      rw [le_div_iff₀ ht]
      nlinarith [mul_le_mul_of_nonneg_right hab hb0.le]
    have hhi : a*b/(a+b) ≤ b := by
      rw [div_le_iff₀ ht]
      nlinarith [sq_nonneg b]
    have lo := Real.sqrt_le_sqrt hlo
    rw [Real.sqrt_div hb0.le,show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at lo
    have hi := Real.sqrt_le_sqrt hhi
    have one : 1 ≤ √b := by simpa using Real.sqrt_le_sqrt hb
    unfold peak
    constructor
    · rw [Real.le_sqrt (by positivity) (by positivity),div_pow, Real.sq_sqrt (sqrt_nonneg _)]
      linarith
    · rw [Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (sqrt_nonneg _)]
      linarith

open Saddle Saddle.Oracle Saddle.Hard Saddle.Hard.Sample Saddle.Budgets

/-- The diagonal G bounds are D−1, so that the *full* diagonal bounds are D. -/
def introParams (D : ℝ) (hD : 1 ≤ D) : Params :=
  ⟨1,1,1,1,D-1,D-1,√D,by norm_num,by norm_num,le_rfl,le_rfl,
    sub_nonneg.mpr hD,sub_nonneg.mpr hD,Real.sqrt_nonneg _⟩

theorem intro_price :
    ∃ L : ℝ, 0 < L ∧ ∀ (D : ℝ) (hD : 1 ≤ D),
      Multi.Price (introParams D hD) 2 (1/2) (full D D (√D) / L)
        (fun w ↦ w.f = quad 1 ∧ w.g = quad 1 ∧ SmoothPayoff w.G) := by
  obtain ⟨K,hK,h⟩ := Multi.price_G
  refine ⟨2*K,by positivity,fun D hD ↦ ?_⟩
  have hw := h (introParams D hD) (1/2) (by norm_num) le_rfl (.inl rfl)
  dsimp only [introParams] at hw
  rw [Instance.restart_half,Nat.cast_one,one_mul,← unnormalize _ (by norm_num)
    (by norm_num) (sub_nonneg.mpr hD) (sub_nonneg.mpr hD),mul_one, sqrt_one, div_one,div_one] at hw
  have hh := (equivalent (sub_nonneg.mpr hD) (sub_nonneg.mpr hD) (sqrt_nonneg D)).1
  rw [show 1+(D-1) = D by ring] at hh
  have hb : full D D (√D) / (2*K) ≤ target (D-1) (D-1) (√D) / K := by
    rw [show full D D (√D) / (2*K) = (full D D (√D) / 2) / K by ring]
    exact div_le_div_of_nonneg_right (by linarith) hK.le
  obtain ⟨d,hd⟩ := hw
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  obtain ⟨w,hs,hc⟩ := hd Ω σ P hp
  exact ⟨w,hs,(ENNReal.ofReal_le_ofReal hb).trans_lt hc⟩

theorem intro_no_root (C : ℝ) (hc : 0 < C) :
    ∃ (D : ℝ) (hD : 1 ≤ D), 4 ≤ D ∧
      Multi.Price (introParams D hD) 2 (1/2) (C * (1 + √(D-1) + √D))
        (fun w ↦ w.f = quad 1 ∧ w.g = quad 1 ∧ SmoothPayoff w.G) := by
  obtain ⟨L,hL,h⟩ := intro_price
  obtain ⟨D,h4,hu⟩ := unbounded_gap (L*C) (by positivity)
  have hD : 1 ≤ D := by linarith
  rw [max_self] at hu
  have hb : C * (1 + √(D-1) + √D) ≤ full D D (√D) / L := by
    rw [le_div_iff₀ hL]
    linarith only [hu]
  obtain ⟨d,hd⟩ := h D hD
  refine ⟨D,hD,h4,d,?_⟩
  intro Ω _ σ _ P hp
  obtain ⟨w,hs,hc'⟩ := hd Ω σ P hp
  exact ⟨w,hs,(ENNReal.ofReal_le_ofReal hb).trans_lt hc'⟩

/-- The second example in the related work section. D = t^8. -/
theorem uneven (t : ℝ) (ht : 1 ≤ t) :
    t^5 ≤ full (t^8) (t^4) (t^4) ∧ full (t^8) (t^4) (t^4) ≤ 2*t^5 := by
  have ht0 : 0 < t := by linarith
  have h₁ : t^4 ≤ t^10 := pow_le_pow_right₀ ht (by decide)
  have h₂ : t^8 ≤ t^10 := pow_le_pow_right₀ ht (by decide)
  unfold full
  rw [show t^8*t^4 = (t^6)^2 by ring,Real.sqrt_sq (by positivity)]
  constructor
  · rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [show 0 ≤ t^8 by positivity,show 0 ≤ t^4 by positivity]
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩

end Saddle.PaperCheck
