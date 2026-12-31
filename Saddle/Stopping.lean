import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From a fixed cap to expected stopping time

The instance distribution and seed distribution are independent. The fixed-cap hardness
hypothesis is supplied for every seed. This module does not construct the hard distribution.
All nonnegative expectations use extended integrals, including for errors of infinite mean.
-/

noncomputable section
namespace Saddle.Stopping

open MeasureTheory
open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure X} {σ : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
  {A B : Set (X × Ω)} {p : ℝ} {T : ℕ}

/-- Integrate a lower bound established for every fixed seed. -/
theorem product_lower (hA : MeasurableSet A)
    (hard : ∀ ω : Ω, p ≤ μ.real {x | (x, ω) ∈ A}) :
    p ≤ (μ.prod σ).real A := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (μ.prod σ) A)).mp
  rw [Measure.prod_apply_symm hA]
  calc
    _ = ∫⁻ _ : Ω, ENNReal.ofReal p ∂σ := by simp
    _ ≤ _ := lintegral_mono fun ω ↦
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr (hard ω)

/-- Integrate an upper bound established for every fixed instance. -/
theorem product_upper (hA : MeasurableSet A) (hp : 0 ≤ p)
    (bound : ∀ x : X, σ.real {ω | (x, ω) ∈ A} ≤ p) :
    (μ.prod σ).real A ≤ p := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (μ.prod σ) A) hp).mp
  rw [Measure.prod_apply hA]
  calc
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal p ∂μ := lintegral_mono fun x ↦
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top σ _) hp).mpr (bound x)
    _ = _ := by simp

/-- A nonnegative expectation dominates the mass of any event times its lower threshold. -/
theorem event_lower {S : Set Ω} (hS : MeasurableSet S) {a : ℝ} (ha : 0 ≤ a)
    {f : Ω → ℝ} (h : ∀ ω ∈ S, a ≤ f ω) :
    ENNReal.ofReal (a * σ.real S) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂σ := by
  rw [ENNReal.ofReal_mul ha, ofReal_measureReal]
  calc
    _ = ∫⁻ ω, S.indicator (fun _ ↦ ENNReal.ofReal a) ω ∂σ := by
      rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply MeasurableSet.univ]
      simp
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      by_cases hw : ω ∈ S
      · rw [Set.indicator_of_mem hw]
        exact ENNReal.ofReal_le_ofReal (h ω hw)
      · rw [Set.indicator_of_notMem hw]
        exact bot_le

/-- Markov at T+1, the first possible integer cost above the cap. -/
theorem overrun {N : Ω → ℕ} (hm : MeasurableSet {ω | T < N ω})
    (hc : (∫⁻ ω, (N ω : ℝ≥0∞) ∂σ) ≤ ENNReal.ofReal (((T : ℝ) + 1) / 32)) :
    σ.real {ω | T < N ω} ≤ 1 / 32 := by
  have hp : 0 < (T : ℝ) + 1 := by positivity
  have h := event_lower (σ := σ) (f := fun ω ↦ (N ω : ℝ)) hm hp.le
    (fun ω hw ↦ by
      change T < N ω at hw
      exact_mod_cast Nat.succ_le_of_lt hw)
  simp only [ENNReal.ofReal_natCast] at h
  have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h.trans hc)
  apply le_of_mul_le_mul_left _ hp
  linarith

/-- A capped failure remains a failure unless the algorithm attempts a further call. -/
theorem product_failure {N : X × Ω → ℕ}
    (hA : MeasurableSet A) (hN : Measurable N)
    (hard : ∀ ω : Ω, 99 / 100 ≤ μ.real {x | (x, ω) ∈ A})
    (agree : ∀ z ∈ A, N z ≤ T → z ∈ B)
    (cost : ∀ x : X, (∫⁻ ω, (N (x, ω) : ℝ≥0∞) ∂σ) ≤
      ENNReal.ofReal (((T : ℝ) + 1) / 32)) :
    99 / 100 - 1 / 32 ≤ (μ.prod σ).real B := by
  let C := {z | T < N z}
  have hC : MeasurableSet C := measurableSet_lt measurable_const hN
  have hprob : (μ.prod σ).real C ≤ 1 / 32 := by
    refine product_upper hC (by norm_num) ?_
    intro x
    exact overrun (N := fun ω ↦ N (x, ω)) (hC.preimage measurable_prodMk_left) (cost x)
  have hsub : A ⊆ B ∪ C := by
    intro z hz
    rcases le_or_gt (N z) T with h | h
    · exact Or.inl (agree z hz h)
    · exact Or.inr h
  have h := (product_lower (σ := σ) hA hard).trans
    ((measureReal_mono hsub).trans (measureReal_union_le B C))
  linarith

/-- The selected instance is independent of the realized seed. -/
theorem fixed_instance (hB : MeasurableSet B)
    (h : 99 / 100 - 1 / 32 ≤ (μ.prod σ).real B) :
    ∃ x : X, 19 / 20 < σ.real {ω | (x, ω) ∈ B} := by
  by_contra! hbad
  have hu := product_upper (μ := μ) hB (by norm_num : (0 : ℝ) ≤ 19 / 20) hbad
  linarith

/-- The three possible guarantees at a given instance. The error is a distance, assumed
nonnegative where used as such. -/
def MeetsOne (σ : Measure Ω) (r : ℝ) (e : Ω → ℝ) : Prop :=
  2 / 3 ≤ σ.real {ω | e ω ≤ r} ∨
  (∫⁻ ω, ENNReal.ofReal (e ω) ∂σ) ≤ ENNReal.ofReal r ∨
  (∫⁻ ω, ENNReal.ofReal (e ω ^ 2) ∂σ) ≤ ENNReal.ofReal (r ^ 2)

/-- The same event violates all three guarantees. Integrating its pointwise squared
lower bound handles the second moment directly. -/
theorem violates_all {e : Ω → ℝ} {r : ℝ} (hr : 0 < r) (he : Measurable e)
    (h : 19 / 20 < σ.real {ω | 11 / 10 * r < e ω}) : ¬ MeetsOne σ r e := by
  let S := {ω | 11 / 10 * r < e ω}
  have hs : MeasurableSet S := measurableSet_lt measurable_const he
  have hp : (19 : ℝ) / 20 < σ.real S := h
  have hm : r < 11 / 10 * r * σ.real S := by
    linarith only [hr, mul_lt_mul_of_pos_left hp hr]
  have hq : r ^ 2 < (11 / 10 * r) ^ 2 * σ.real S := by
    have hr2 : 0 < r ^ 2 := by positivity
    linarith only [hr2, mul_lt_mul_of_pos_left hp hr2]
  intro good
  rcases good with hprob | hmean | hsq
  · have hsub : {ω | e ω ≤ r} ⊆ Sᶜ := by
      intro ω hw
      change e ω ≤ r at hw
      change ¬11 / 10 * r < e ω
      linarith
    have hcomp := hprob.trans (measureReal_mono hsub)
    rw [measureReal_compl hs] at hcomp
    simp only [probReal_univ] at hcomp
    linarith
  · have hl := event_lower (σ := σ) (f := e) hs
      (show 0 ≤ 11 / 10 * r by positivity) (fun _ hw ↦ le_of_lt hw)
    exact (not_le_of_gt hm) ((ENNReal.ofReal_le_ofReal_iff hr.le).mp (hl.trans hmean))
  · have hl := event_lower (σ := σ) (f := fun ω ↦ e ω ^ 2) hs (sq_nonneg (11 / 10 * r))
      (fun ω hw ↦ by
        change 11 / 10 * r < e ω at hw
        exact (sq_le_sq₀ (by positivity) (by linarith)).mpr hw.le)
    exact (not_le_of_gt hq) ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg r)).mp (hl.trans hsq))

variable {r : X → ℝ} {e capped : X × Ω → ℝ} {N : X × Ω → ℕ}

/-- The fixed-cap hardness input is conditional on the seed. Cap agreement is required
only when the algorithm would have stopped within budget. The instance is chosen once. -/
theorem truncation (hr : Measurable r) (hrp : ∀ x, 0 < r x)
    (he : Measurable e) (hcap : Measurable capped) (hN : Measurable N)
    (hard : ∀ ω : Ω, 99 / 100 ≤ μ.real {x | 11 / 10 * r x < capped (x, ω)})
    (agree : ∀ z, N z ≤ T → capped z = e z)
    (cost : ∀ x : X, (∫⁻ ω, (N (x, ω) : ℝ≥0∞) ∂σ) ≤
      ENNReal.ofReal (((T : ℝ) + 1) / 32)) :
    ∃ x : X, 19 / 20 < σ.real {ω | 11 / 10 * r x < e (x, ω)} ∧
      ¬ MeetsOne σ (r x) (fun ω ↦ e (x, ω)) := by
  have hthreshold : Measurable (fun z : X × Ω ↦ 11 / 10 * r z.1) :=
    measurable_const.mul (hr.comp measurable_fst)
  have hA := measurableSet_lt hthreshold hcap
  have hB := measurableSet_lt hthreshold he
  have hprod := product_failure (μ := μ) (σ := σ) (B := {z | 11 / 10 * r z.1 < e z})
    hA hN hard (fun z hz h ↦ by
      change 11 / 10 * r z.1 < capped z at hz
      rwa [agree z h] at hz) cost
  obtain ⟨x, hx⟩ := fixed_instance hB hprod
  exact ⟨x, hx, violates_all (hrp x) (he.comp measurable_prodMk_left) hx⟩

/-- A guarantee on every instance forces the expected cost above (T+1)/32 on some instance.
This statement also applies when that expectation is infinite. -/
theorem expected_lower (hr : Measurable r) (hrp : ∀ x, 0 < r x)
    (he : Measurable e) (hcap : Measurable capped) (hN : Measurable N)
    (hard : ∀ ω : Ω, 99 / 100 ≤ μ.real {x | 11 / 10 * r x < capped (x, ω)})
    (agree : ∀ z, N z ≤ T → capped z = e z)
    (good : ∀ x, MeetsOne σ (r x) (fun ω ↦ e (x, ω))) :
    ∃ x : X, ENNReal.ofReal (((T : ℝ) + 1) / 32) < ∫⁻ ω, (N (x, ω) : ℝ≥0∞) ∂σ := by
  by_contra! hcost
  obtain ⟨x, _, hfail⟩ := truncation hr hrp he hcap hN hard agree hcost
  exact hfail (good x)

end Saddle.Stopping
