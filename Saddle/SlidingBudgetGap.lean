import Saddle.SlidingBudgetPack

/-!
# Fixed-comparator gap for the actual sorted list

The exact lower bound by half the squared distance holds pointwise. An integrable
majorant for the gap gives the integrability required to restart at a random point.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Budgets Saddle.Holder MeasureTheory
open scoped RealInnerProductSpace
variable {W U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System W U} {M N c R ε : ℝ} {D : Bill}
variable {p q : TermData} {G : Link O X Y M N c D} {w : W}
  {f : Remainder X p} {g : Remainder Y q} {z : Energy.Pair X Y}

abbrev Layout (G : Link O X Y M N c D) (w : W) (f : Remainder X p) (g : Remainder Y q) :=
  Packing (left Y f) (right X g) (joint G w)

def blocks (G : Link O X Y M N c D) (w : W) (f : Remainder X p)
    (g : Remainder Y q) : Layout G w f g :=
  pack _ _ _ (joint_active G w) (fun _ ↦ rfl) (fun _ ↦ rfl)

def levelsAt (L : Layout G w f g) (hr : 0 < R) :=
  arranged L.parts L.enabled hr (R / 4)

theorem block_values (L : Layout G w f g) (hr : 0 < R) (u : Energy.Pair X Y) :
    funcs (levelsAt L hr) u = remainderSum f.val g.val u + ‖u‖ ^ 2 / 2 := by
  rw [levelsAt, arranged_funcs, L.fn]
  rfl

theorem block_operator (L : Layout G w f g) (hr : 0 < R) (u : Energy.Pair X Y) :
    ops (levelsAt L hr) u = phi G w u := by
  rw [levelsAt, arranged_ops, L.op]
  rfl

theorem block_series (L : Layout G w f g) (hr : 0 < R) {r : ℝ} (hi : r ≤ R) :
    series 0 1 r (levelsAt L hr) ≤ R / 4 :=
  arranged_series L.parts L.enabled hr (by positivity) L.bound hi

theorem comparator (L : Layout G w f g) (hr : 0 < R)
    (hz : Solution G w f.val g.val z) (u : Energy.Pair X Y) :
    ‖u - z‖ ^ 2 / 2 ≤ gap (levelsAt L hr) 1 0 0 0 z u := by
  simp only [gap, pref, aff, one_smul, zero_smul, add_zero, zero_add, one_mul,
    block_operator, block_values]
  linarith only [hz.comparator u]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {u : Ω → Energy.Pair X Y} {C : Ω → ℝ}

/-- The fixed comparison can be integrated without assuming integrability of
the new squared distance or of the gap as a separate premise. -/
theorem expected_comparator (L : Layout G w f g) (hr : 0 < R)
    (hz : Solution G w f.val g.val z) (hu : AEStronglyMeasurable u μ)
    (hc : Integrable C μ)
    (hb : ∀ᵐ ω ∂μ, gap (levelsAt L hr) 1 0 0 0 z (u ω) ≤ C ω) :
    Integrable (fun ω ↦ ‖u ω - z‖ ^ 2) μ ∧ (∫ ω, ‖u ω - z‖ ^ 2 ∂μ) ≤ 2 * ∫ ω, C ω ∂μ := by
  have hm : ∀ᵐ ω ∂μ, ‖u ω - z‖ ^ 2 ≤ 2 * C ω := by
    filter_upwards [hb] with ω h
    linarith only [h, comparator L hr hz (u ω)]
  have hi : Integrable (fun ω ↦ ‖u ω - z‖ ^ 2) μ :=
    (hc.const_mul 2).mono_nonneg ((hu.sub aestronglyMeasurable_const).norm.pow 2)
      (ae_of_all _ fun _ ↦ sq_nonneg _) hm
  refine ⟨hi, (integral_mono_ae hi (hc.const_mul 2) hm).trans_eq ?_⟩
  rw [integral_const_mul]

theorem half_radius (L : Layout G w f g) (hr : 0 < R)
    (hz : Solution G w f.val g.val z) (hu : AEStronglyMeasurable u μ)
    (hc : Integrable C μ)
    (hb : ∀ᵐ ω ∂μ, gap (levelsAt L hr) 1 0 0 0 z (u ω) ≤ C ω)
    {r : ℝ} (hi : r ≤ R) (he : (∫ ω, C ω ∂μ) ≤ series 0 1 r (levelsAt L hr)) :
    Integrable (fun ω ↦ ‖u ω - z‖ ^ 2) μ ∧ (∫ ω, ‖u ω - z‖ ^ 2 ∂μ) ≤ R / 2 := by
  obtain ⟨ha, he'⟩ := expected_comparator L hr hz hu hc hb
  exact ⟨ha, by linarith only [he', he, block_series L hr hi]⟩

end Saddle.Stochastic.Sliding
