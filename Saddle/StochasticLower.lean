import Saddle.WangLi
import Saddle.TracePrice
import Saddle.Restart

/-! The fixed squared radius and the actual coupling count in Table 4. -/
noncomputable section
namespace Saddle.Hard.Sample.Multi
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace Saddle.Stochastic Saddle.PaperCheck
open scoped ENNReal

local instance LowerMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance LowerBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

theorem stage_factor {R ε : ℝ} (he : 0 < ε) (hu : ε ≤ R/4) :
    (Stochastic.stages R ε : ℝ) ≤ 3 * (2 * log (√R/√ε)) := by
  have hr : 0 < R := by linarith
  have h2 : (1:ℝ) / 2 ≤ log 2 := by
    have hh := log_half (ε := 1/2) (by norm_num) le_rfl
    norm_num at hh
    linarith
  have h₁ : 1 ≤ R/ε := (one_le_div he).mpr (by linarith)
  have hh : 1 ≤ log (R/ε) := by
    have hl := log_le_log (by norm_num : (0:ℝ) < 2^2)
      (show (2:ℝ)^2 ≤ R/ε by rw [le_div_iff₀ he]; linarith)
    rw [log_pow] at hl
    norm_num at hl
    linarith
  have hc := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h₁)
  have hb : logb 2 (R/ε) ≤ 2 * log (R/ε) := by
    rw [Real.logb,div_le_iff₀ (by linarith : 0 < log 2)]
    nlinarith
  rw [← Real.sqrt_div hr.le,Real.log_sqrt (by positivity)]
  unfold Stochastic.stages
  linarith

theorem sqrt_ratio {R ε : ℝ} (he : 0 < ε) (hu : ε ≤ R/4) : √ε ≤ √R/2 := by
  simpa only [Real.sqrt_div (by linarith : 0 ≤ R),show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num] using
    Real.sqrt_le_sqrt hu

theorem coupling_sphere {A : Params} {D δ price : ℝ}
    (h : AbsolutePrice (combined A) D δ price) :
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Method Ω d),
      (∀ (w : Instance (V d) (V d) A) r, w.f = quad A.μx → w.g = quad A.μy → SmoothPayoff w.G →
        SaddleAt w.objective r → ‖r‖ = D →
        (∀ᵐ ω ∂σ, ∃ t, stopsAt P (info w) (start ω) t) ∧
        Stopping.MeetsOne σ δ (fun ω ↦ ‖answerAt P (info w) ω - r‖)) →
      ∃ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx ∧ w.g = quad A.μy ∧
        SmoothPayoff w.G ∧ SaddleAt w.objective r ∧ ‖r‖ = D ∧
        ENNReal.ofReal price < ∫⁻ ω, (callsAt P (info w) 2 ω : ℝ≥0∞) ∂σ := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  let Q := single P 2 (known A)
  have hm : JointRules Q := single_joint P 2 _ (known_meas A)
  let U := fun ω ↦ (Q ω).change (stripInfo A)
  let N := fun w : Full (V d) (V d) (combined A) ↦ fun ω ↦ (Q ω).index (GInfo (loosen w))
  obtain ⟨w,r,hf,hs,hr,hc⟩ := h Ω σ U N (hm.strip A) (by
    intro w r hf hs hr
    apply Succeeds.recode
    have hfree : ∀ i, i ≠ (2 : Oracle.Id) → info (loosen w) i = known A i := by
      intro i hi
      fin_cases i
      · exact fixed_f rfl
      · exact fixed_g rfl
      · exact (hi rfl).elim
    have ht : SaddleAt (loosen w).objective r := by
      change SaddleAt w.separate.objective r
      rwa [Full.same_objective]
    obtain ⟨hh,he⟩ := hp (loosen w) r rfl rfl (smooth_loosen hf) ht hr
    have ha := hh.mono (actual P (info (loosen w)) 2)
    exact (criterion_iff hm (G_observable (loosen w))
      (show Measurable (fun z : Pt d ↦ ‖z-r‖) by fun_prop)).mp
      (accuracy hfree (N := callsAt P (info (loosen w)) 2)
        (Z := answerAt P (info (loosen w))) ⟨ha,he⟩))
  have ht : SaddleAt (loosen w).objective r := by
    change SaddleAt w.separate.objective r
    rwa [Full.same_objective]
  have hfree : ∀ i, i ≠ (2 : Oracle.Id) → info (loosen w) i = known A i := by
    intro i hi
    fin_cases i
    · exact fixed_f rfl
    · exact fixed_g rfl
    · exact (hi rfl).elim
  have hh := (hp (loosen w) r rfl rfl (smooth_loosen hf) ht hr).1
  exact ⟨loosen w,r,rfl,rfl,smooth_loosen hf,ht,hr,
    hc.trans_eq (cost hfree (hh.mono (actual P (info (loosen w)) 2)))⟩

def stageWeight (A : Params) (R ε : ℝ) : ℝ :=
  if 4 ≤ max (max (1+A.Lxx) (1+A.Lyy)) A.Lxy then (Stochastic.stages R ε : ℝ) else 1

/-- Fixed radius chosen before the method, with the supplied normalized parameters.
The other two labels can be evaluated arbitrarily many times. -/
theorem table_G :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Params), A.μx = 1 → A.μy = 1 →
    ∀ (R ε : ℝ), 0 < ε → ε ≤ R/4 →
    ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
      (P : Method Ω d),
      (∀ (w : Instance (V d) (V d) A) r, w.f = quad A.μx → w.g = quad A.μy → SmoothPayoff w.G →
        SaddleAt w.objective r → ‖r‖ = √R →
        (∀ᵐ ω ∂σ, ∃ t, stopsAt P (info w) (start ω) t) ∧
        Stopping.MeetsOne σ (√ε) (fun ω ↦ ‖answerAt P (info w) ω - r‖)) →
      ∃ (w : Instance (V d) (V d) A) (r : Pt d), w.f = quad A.μx ∧ w.g = quad A.μy ∧
        SmoothPayoff w.G ∧ SaddleAt w.objective r ∧ ‖r‖ = √R ∧
        ENNReal.ofReal (Budgets.target A.Lxx A.Lyy A.Lxy * stageWeight A R ε / C) <
          ∫⁻ ω, (callsAt P (info w) 2 ω : ℝ≥0∞) ∂σ := by
  obtain ⟨K,hK,h⟩ := sphere_price
  refine ⟨24*K,by positivity,?_⟩
  intro A hx hy R ε he hu
  have hr : 0 < R := by linarith
  let B := combined A
  have h1 : Budgets.target A.Lxx A.Lyy A.Lxy ≤ 8*rescaled B := by
    have hc : couplingCost B ≤ 4*Full.complexity B := by
      have hh := (Comparison.equivalent (sub_nonneg.mpr ((one_le_div B.hx).mpr B.hLx))
        (sub_nonneg.mpr ((one_le_div B.hy).mpr B.hLy)) (div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy)))).2
      rwa [add_sub_cancel,add_sub_cancel] at hh
    have hm : Full.complexity B ≤ √2 * rescaled B :=
      (max_compare (div_pos (B.hx.trans_le B.hLx) B.hx).le
        (div_pos (B.hy.trans_le B.hLy) B.hy).le (div_nonneg B.hxy (sqrt_nonneg _))).2
    have hn : 0 ≤ rescaled B := sqrt_nonneg _
    have hl : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have ha := (Axis.transfer A (√ε/√R)).1
    simp only [Budgets.originalTarget,hx,hy,one_mul,Real.sqrt_one,div_one] at ha
    rw [Budgets.target,← ha]
    linarith [mul_le_mul_of_nonneg_right hl hn]
  have h2 : stageWeight A R ε ≤ 3 * multiplier B (√ε / √R) := by
    rw [(Axis.transfer A _).2]
    simp only [scaleOf,factor,hx,hy,one_mul,Real.sqrt_one,div_one,stageWeight,one_div, inv_div]
    split
    · exact stage_factor he hu
    · norm_num
  have hh : 0 ≤ stageWeight A R ε := by unfold stageWeight; split <;> positivity
  have hm : 0 ≤ rescaled B := sqrt_nonneg _
  have hb : Budgets.target A.Lxx A.Lyy A.Lxy * stageWeight A R ε / (24*K) ≤
      rescaled B * multiplier B (√ε/√R) / K := by
    rw [div_le_div_iff₀ (by positivity) hK]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 hh (by positivity)) hK.le]
  obtain ⟨d,h⟩ := coupling_sphere (A := A) (h B _ _ (sqrt_pos_of_pos hr)
    (sqrt_pos_of_pos he) (sqrt_ratio he hu))
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  obtain ⟨w,r,hf,hg,hs,ha,hr',hc⟩ := h Ω σ P hp
  exact ⟨w,r,hf,hg,hs,ha,hr',(ENNReal.ofReal_le_ofReal hb).trans_lt hc⟩

end Saddle.Hard.Sample.Multi
