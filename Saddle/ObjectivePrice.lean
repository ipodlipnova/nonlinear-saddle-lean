import Saddle.TracePrice

/-!
# Individual oracle lower bounds at relative accuracy

Theorem 2.3(b) of the revised paper. A method can use both other oracles
without charge. Only the conditioning of the selected objective determines
whether there is a logarithmic factor in the lower bound.
-/

noncomputable section
namespace Saddle.Hard.Sample.Multi
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal

local instance ObjectiveMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance ObjectiveBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

/-- Lower bound with the threshold applied to the paid objective only. -/
def objectiveRate (κ ε : ℝ) : ℝ :=
  √κ * (if 4 ≤ κ then 2 * log (1 / ε) else 1) / 16384

/-- Transfer an axis lower bound to the actual count on the three-oracle transcript. -/
theorem price_axis {A : Params} {j : Oracle.Id} {κ ε : ℝ}
    {free : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop}
    (hfree : ∀ {d : ℕ} (w : Instance (V d) (V d) A), (∀ x y, w.G x y = 0) →
      free w → ∀ i, i ≠ j → info w i = known A i)
    (h : AxisHistory A κ ε (fun w ↦ info w j) free) :
    Price A j ε (objectiveRate κ ε) (fun w ↦ (∀ x y, w.G x y = 0) ∧ free w) := by
  apply actual_price
  apply reduction
  · intro d w hw
    exact hfree w hw.1 hw.2
  obtain ⟨T, d, hT, hh⟩ := h
  refine ⟨d, ?_⟩
  intro Ω _ σ _ P hp hs
  have hm := (joint_iff_finite P).mpr hp
  obtain ⟨w, h0, hf, hw⟩ := hh Ω σ P (fun w ω ↦ (P ω).index (info w j))
    fun w r h0 hf hr ↦ (criterion_iff hm (info_meas w j) (error_observable _ r)).mp
      (hs w r ⟨h0, hf⟩ hr)
  refine ⟨w, ⟨h0, hf⟩, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hw⟩
  unfold objectiveRate
  linarith only [hT]

/-- The paid objective is f. The free objective g is a known quadratic and G vanishes. -/
theorem price_f_rate (A : Params) (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1 / 2) :
    Price A 0 ε (objectiveRate (A.Lf / A.μx) ε)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.g = quad A.μy ∧ InfDiff w.f) := by
  refine price_axis ?_ (smooth_f A he hu)
  intro d w h0 hf i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact fixed_g hf.1
  · exact fixed_G h0

/-- The paid objective is g. The free objective f is a known quadratic and G vanishes. -/
theorem price_g_rate (A : Params) (ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1 / 2) :
    Price A 1 ε (objectiveRate (A.Lg / A.μy) ε)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.f = quad A.μx ∧ InfDiff w.g) := by
  refine price_axis ?_ (smooth_g A he hu)
  intro d w h0 hg i hi
  fin_cases i
  · exact fixed_f hg.1
  · exact (hi rfl).elim
  · exact fixed_G h0

/-- The uniform lower bound holds for every admissible condition number. -/
theorem objectiveRate_base (κ ε : ℝ) (he : 0 < ε) (hu : ε ≤ 1 / 2) :
    √κ / 16384 ≤ objectiveRate κ ε := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_mul_of_one_le_right (sqrt_nonneg κ)
  split
  · exact log_half he hu
  · exact le_rfl

/-- The logarithmic term is available at and above four. -/
theorem objectiveRate_log (κ ε : ℝ) (hk : 4 ≤ κ) :
    objectiveRate κ ε = √κ * log (1 / ε) / 8192 := by
  rw [objectiveRate, if_pos hk]
  ring

end Saddle.Hard.Sample.Multi
