import Saddle.RadiusObjectiveAxis
import Saddle.StochasticLower

/-!
Table 4, deterministic contributions of f and g. Both the hypothesis and the
conclusion use the actual adaptive multi-oracle transcript at squared radius Γ.
-/
noncomputable section
namespace Saddle.Hard.Sample.Multi
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace Saddle.Stochastic
open scoped ENNReal

variable {Γ ε : ℝ} {A : Params}

/-- The factor in the first two lower-bound columns of Table 4. -/
def objectiveStages (κ Γ ε : ℝ) : ℝ :=
  √κ * (if 4 ≤ κ then (Stochastic.stages Γ ε : ℝ) else 1)

theorem rel_rad (he : 0 < ε) (hu : ε ≤ Γ/4) :
    0 < √(ε/Γ) ∧ √(ε/Γ) ≤ 1/2 := by
  have hr : 0 < Γ := by linarith
  rw [Real.sqrt_div he.le]
  refine ⟨by positivity, (div_le_iff₀ (sqrt_pos.mpr hr)).mpr ?_⟩
  linarith only [sqrt_ratio he hu]

theorem objectiveStages_le (κ : ℝ) (he : 0 < ε) (hu : ε ≤ Γ/4) :
    objectiveStages κ Γ ε / 49152 ≤ objectiveRate κ √(ε/Γ) := by
  rw [objectiveStages,objectiveRate,Real.sqrt_div he.le,one_div,inv_div]
  split
  · linarith only [mul_le_mul_of_nonneg_left (stage_factor he hu) (sqrt_nonneg κ)]
  · linarith only [sqrt_nonneg κ]

/-- Every method achieving expected squared error ε at this precise initial radius
makes the stated number of calls on some member of the same family. -/
def SquaredPrice (A : Params) (j : Oracle.Id) (Γ ε price : ℝ)
    (hard : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop) : Prop :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Method Ω d),
    (∀ (w : Instance (V d) (V d) A) r, hard w → SaddleAt w.objective r →
      distance A 0 r ^ 2 = Γ →
      (∀ᵐ ω ∂σ, ∃ t, stopsAt P (info w) (start ω) t) ∧
      (∫⁻ ω, ENNReal.ofReal (distance A (answerAt P (info w) ω) r ^ 2) ∂σ) ≤ ENNReal.ofReal ε) →
    ∃ (w : Instance (V d) (V d) A) (r : Pt d), hard w ∧ SaddleAt w.objective r ∧
      distance A 0 r ^ 2 = Γ ∧
      ENNReal.ofReal price < ∫⁻ ω, (callsAt P (info w) j ω : ℝ≥0∞) ∂σ

theorem fixed_transfer {j : Oracle.Id} {p q : ℝ}
    {old hard : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop}
    (he : 0 < ε) (hr : 0 < Γ) (hprice : p ≤ q)
    (hf : ∀ {d} (w : Instance (V d) (V d) A), old w → hard w ∧ FixedStart w √Γ)
    (h : Price A j √(ε/Γ) q old) : SquaredPrice A j Γ ε p hard := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  obtain ⟨w,hw,hc⟩ := h Ω σ P (by
    intro w r hw hs
    obtain ⟨h0,z,hz,hρ⟩ := hf w hw
    have hr' : distance A 0 r ^ 2 = Γ := by
      rw [w.saddle_exists.unique hs hz,hρ,sq_sqrt hr.le]
    obtain ⟨ht,ha⟩ := hp w r h0 hs hr'
    refine ⟨ht,Or.inr (Or.inr ?_)⟩
    rw [mul_pow,sq_sqrt (div_pos he hr).le,hr',div_mul_cancel₀ _ hr.ne']
    exact ha)
  obtain ⟨h0,z,hz,hρ⟩ := hf w hw
  exact ⟨w,z,h0,hz,by rw [hρ,sq_sqrt hr.le],
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hprice) hc⟩

/-- Expected number of f calls. All g and G calls may be used for free. -/
theorem squared_f (A : Params) (he : 0 < ε) (hu : ε ≤ Γ/4) :
    SquaredPrice A 0 Γ ε (objectiveStages (A.Lf/A.μx) Γ ε / 49152)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.g = quad A.μy ∧ InfDiff w.f) := by
  have hr : 0 < Γ := by linarith
  obtain ⟨hp,hq⟩ := rel_rad he hu
  refine fixed_transfer he hr (objectiveStages_le _ he hu) ?_
    (relative_f A hp hq (sqrt_pos.mpr hr))
  exact fun _ hw ↦ ⟨⟨hw.1,hw.2.1,hw.2.2.1⟩,hw.2.2.2⟩

/-- Expected number of g calls. All f and G calls may be used for free. -/
theorem squared_g (A : Params) (he : 0 < ε) (hu : ε ≤ Γ/4) :
    SquaredPrice A 1 Γ ε (objectiveStages (A.Lg/A.μy) Γ ε / 49152)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.f = quad A.μx ∧ InfDiff w.g) := by
  have hr : 0 < Γ := by linarith
  obtain ⟨hp,hq⟩ := rel_rad he hu
  refine fixed_transfer he hr (objectiveStages_le _ he hu) ?_
    (relative_g A hp hq (sqrt_pos.mpr hr))
  exact fun _ hw ↦ ⟨⟨hw.1,hw.2.1,hw.2.2.1⟩,hw.2.2.2⟩

end Saddle.Hard.Sample.Multi
