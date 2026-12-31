import Saddle.TraceEuclidean
import Saddle.TraceActual
noncomputable section
namespace Saddle.Oracle.Trace.Finite
open Saddle.Energy Real MeasureTheory Saddle.Budgets Saddle.Hard.Sample
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
open Saddle.Comparison Saddle.Hard.Axis

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- Corollary 2.6. L bounds blocks of the full objective. -/
theorem common (B : Shape) {L : ℝ} (hx : B.Lx ≤ L) (hy : B.Ly ≤ L)
    (hc : B.Lxy ≤ L) (u : Pair X Y) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Implements p ∧ ∀ w : Full X Y B,
      let z := p.run (fun _ ↦ w.reply)
      (∀ r, SaddleAt w.F r → distance B.params z r ≤ 1/2 * distance B.params u r) ∧
      (p.total w.reply : ℝ) ≤ (24*√2*factor 4) * L / √(B.μx*B.μy) := by
  obtain ⟨p,hp,h⟩ := full B (ε := 1/2) (by norm_num) u
  have he : Full.complexity B ≤ 2*√2*L/√(B.μx*B.μy) :=
    common_original B.hx B.hy B.hLx B.hLy B.hxy hx hy hc
  have hn := zero_le_one.trans (factor_one 4)
  refine ⟨p,hp,fun w ↦ ⟨(h w).1,(h w).2.trans ?_⟩⟩
  rw [Instance.restart_half,Nat.cast_one,one_mul]
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ 12*factor 4 by positivity)).trans_eq
  ring

theorem common_price : ∃ K : ℝ, 0 < K ∧ ∀ (B : Shape) (L : ℝ), B.Lxy = L →
    PaperCostFull B (1/2) (L / √(B.μx * B.μy) / K) := by
  obtain ⟨K,hK,h⟩ := common_lower
  exact ⟨K,hK,fun B L hL ↦ cost_full (h B L hL)⟩

/-- Even arbitrary free calls to both objectives do not make a uniform
square-root-plus-cross bound possible. -/
theorem no_root (C : ℝ) (hc : 0 < C) :
    ∃ t : ℝ, 1 ≤ t ∧ Multi.Price (testFamily t) 2 (1/2) (C*(1+t^2+t^2))
      (fun w ↦ w.f = quad 1 ∧ w.g = quad 1 ∧ SmoothPayoff w.G) := by
  obtain ⟨K,hK,h⟩ := Multi.price_G
  let t := 1+3*K*C
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have he : 1+t^2+t^2 ≤ 3*t^2 := by nlinarith
  have hb : C*(1+t^2+t^2) ≤ (1+t^2+t^2+t^3)/K := by
    apply (le_div_iff₀ hK).mpr
    have hu : 3*K*C < t := by unfold t; linarith
    linarith only [mul_le_mul_of_nonneg_left he (mul_pos hK hc).le,
      mul_lt_mul_of_pos_right hu (by nlinarith : 0 < t^2),sq_nonneg t]
  have hw := h (testFamily t) (1/2) (by norm_num) le_rfl (.inl rfl)
  dsimp only [testFamily] at hw
  rw [Instance.restart_half,Nat.cast_one,one_mul,gap ht] at hw
  obtain ⟨d,hd⟩ := hw
  refine ⟨t,ht,d,?_⟩
  intro Ω _ σ _ P hp
  obtain ⟨w,hh,hc'⟩ := hd Ω σ P hp
  exact ⟨w,hh,(ENNReal.ofReal_le_ofReal hb).trans_lt hc'⟩

end Saddle.Oracle.Trace.Finite
