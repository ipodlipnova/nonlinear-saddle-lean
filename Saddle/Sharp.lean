import Saddle.SmoothLower
import Saddle.RateBridge

/-! Upper and lower bounds on the same scale. In the lower bounds a method only
needs to be correct for infinitely differentiable inputs. -/
noncomputable section
namespace Saddle.Hard.Sample
open MeasureTheory Saddle.Hard.Axis Saddle.Oracle Real
open scoped ENNReal

theorem SmoothPriceG.reduce {A : Params} {p q ε : ℝ} (h : SmoothPriceG A ε p) (hu : q ≤ p) :
    SmoothPriceG A ε q := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P N hm hp
  obtain ⟨w,hf,hg,hs,hw⟩ := h Ω σ P N hm hp
  exact ⟨w,hf,hg,hs,(ENNReal.ofReal_le_ofReal hu).trans_lt hw⟩

theorem common_lower : ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (L : ℝ), B.Lxy = L →
    SmoothPrice B (1/2) (L / √(B.μx * B.μy) / K) := by
  obtain ⟨K,hK,h⟩ := smooth_full
  refine ⟨K,hK,?_⟩
  intro B L hB
  subst L
  apply (h B (1/2) (by norm_num) le_rfl).reduce
  exact div_le_div_of_nonneg_right ((cross_le B).trans
    (le_mul_of_one_le_right (sqrt_nonneg _) (factor_bounds _ _ _ (by norm_num) le_rfl).1)) hK.le

theorem match_rate {Q R F K : ℝ} (hQ : 0 ≤ Q) (hK : 0 < K) (h : R ≤ 2*F) :
    R*Q/(2*K) ≤ Q*F/K := by
  rw [div_le_div_iff₀ (by positivity) hK]
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hQ hK.le)]

/-- Theorems 2.3 and 9.1 on a common scale, for a halving and in the logarithmic regime. -/
theorem sharp_full : ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (B.Lx/B.μx) (B.Ly/B.μy)) (B.Lxy / √(B.μx*B.μy))) →
    let Q := (Budgets.restarts ε : ℝ) * Full.complexity B
    SmoothPrice B ε (Q/K) ∧
    ∀ (d : ℕ) (u : Pt d), ∃ p : Tree (V d), ∀ w : Full (V d) (V d) B,
      (∀ r, SaddleAt w.F r → distance B.params (p.run (fun _ ↦ w.reply)) r ≤
        ε*distance B.params u r) ∧
      (p.total w.reply : ℝ) ≤ 12 * Budgets.factor 4 * Q := by
  obtain ⟨K,hK,h⟩ := smooth_full
  refine ⟨2*K,by positivity,?_⟩
  intro B ε he hu hc Q
  refine ⟨(h B ε he hu).reduce (match_rate (sqrt_nonneg _) hK
    (restart_compare _ _ _ he hu hc)),?_⟩
  intro d u
  obtain ⟨p,hp⟩ := Full.upper B he u
  exact ⟨p,fun w ↦ ⟨(hp w).1,(hp w).2.trans_eq (by unfold Q;ring)⟩⟩

/-- Corollary 2.4. The upper bound includes all three counters on one run. -/
theorem sharp_G : ∃ K : ℝ, 0 < K ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    (ε = 1/2 ∨ 4 ≤ max (max (1+A.Lxx/A.μx) (1+A.Lyy/A.μy)) (A.Lxy / √(A.μx*A.μy))) →
    let R := (Budgets.restarts ε : ℝ)
    let Q := R * Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy
    SmoothPriceG A ε (Q/K) ∧
    ∀ (d : ℕ) (u : Pt d), ∃ p : Tree (V d), ∀ w : Instance (V d) (V d) A,
      let o := Instance.oracle A w
      (∀ r, SaddleAt w.objective r → distance A (p.run o) r ≤ ε*distance A u r) ∧
      (p.count o 0 : ℝ) ≤ R * (Budgets.factor 4 * √(A.Lf/A.μx)) ∧
      (p.count o 1 : ℝ) ≤ R * (Budgets.factor 4 * √(A.Lg/A.μy)) ∧
      (p.count o 2 : ℝ) ≤ 3 * Budgets.factor 4 * Q := by
  obtain ⟨K,hK,h⟩ := smooth_G
  refine ⟨2*K,by positivity,?_⟩
  intro A ε he hu hc R Q
  have hn : 0 ≤ Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy := by
    unfold Budgets.originalTarget
    have := A.hxy
    positivity
  refine ⟨(h A ε he hu).reduce (match_rate hn hK (restart_compare _ _ _ he hu hc)),?_⟩
  intro d u
  obtain ⟨p,hp⟩ := Instance.simultaneous A he u
  refine ⟨p,?_⟩
  intro w
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp w
  exact ⟨h₁,h₂,h₃,h₄.trans_eq (by unfold Q R;ring)⟩
end Saddle.Hard.Sample

