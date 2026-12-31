import Saddle.BatchedSequence
import Saddle.SlidingSample

/-! Marginal fixed-query bounds and independent seeds imply the oracle contract
used by the recursive solver, even for its almost surely predictable inputs. -/
noncomputable section
namespace Saddle.Noisy
open MeasureTheory Stochastic.Sliding

variable {Ω T X : Type} [mΩ : MeasurableSpace Ω] [mT : MeasurableSpace T]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℕ → MeasurableSpace Ω}
  {seed : ℕ → Ω → T} {R : X × T → X} {g : X → X} {V : ℝ}

theorem Fresh.observed (h : Fresh μ H R seed g V) (hm : Monotone H) (hu : ∀ n, H n ≤ mΩ) :
    Observed μ H (sequence R seed) g V := by
  intro n x hx
  let y := hx.mk x
  have hh : StronglyMeasurable[H n] y := hx.stronglyMeasurable_mk
  have hxy : x =ᵐ[μ] y := hx.ae_eq_mk
  have hg := h.gradient.comp_measurable hh.measurable
  have hy : Measurable[H (n+1)] y := hh.measurable.mono (hm (Nat.le_succ n)) le_rfl
  have ha := h.response.comp_measurable (hy.prodMk (h.adapted n))
  have hg' : (fun ω ↦ g (y ω)) =ᵐ[μ] fun ω ↦ g (x ω) := by
    filter_upwards [hxy] with ω hw
    rw [hw]
  have ha' : (fun ω ↦ R (y ω, seed n ω)) =ᵐ[μ] fun ω ↦ sequence R seed n ω (x ω) := by
    filter_upwards [hxy] with ω hw
    rw [hw]
    rfl
  refine ⟨hg.aestronglyMeasurable.congr hg',ha.aestronglyMeasurable.congr ha',?_⟩
  let e := fun ω ↦ R (y ω, seed n ω) - g (y ω)
  have he : AEStronglyMeasurable e μ :=
    ((ha.mono (hu _)).sub (hg.mono (hu _))).aestronglyMeasurable
  have hf : StronglyMeasurable[(H n).prod mT]
      (fun z : Ω × T ↦ R (y z.1, z.2) - g (y z.1)) := by
    have hc : Measurable[(H n).prod mT] (fun z : Ω × T ↦ y z.1) :=
      hh.measurable.comp measurable_fst
    exact (h.response.comp_measurable (hc.prodMk measurable_snd)).sub
      (h.gradient.comp_measurable hc)
  obtain ⟨hi,hc,hv⟩ := conditional_moments (hu n) ((h.adapted n).mono (hu _) le_rfl)
    (h.independent n) hf (fun ω ↦ h.finite n (y ω)) (fun ω ↦ h.mean n (y ω))
    (fun ω ↦ h.variance n (y ω))
  have hn : Noise μ (H n) e V :=
    Noise.of_conditional (hu n) ((memLp_two_iff_integrable_sq_norm he).mpr hi) hc hv
  have he' : e =ᵐ[μ] fun ω ↦ sequence R seed n ω (x ω) - g (x ω) := ha'.sub hg'
  refine ⟨hn.sq.ae_eq he',(condExp_congr_ae he'.symm).trans hn.mean,?_⟩
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hn.variance
  filter_upwards [he'] with ω hw
  rw [hw]

end Saddle.Noisy
