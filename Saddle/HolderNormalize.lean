import Saddle.HolderScale
import Saddle.HolderSaddle
import Saddle.Batched

/-! # Normalizing the sampled model -/
noncomputable section
namespace Saddle.Holder
open Saddle.Energy Saddle.Oracle Saddle.Normalization Saddle.Stochastic
open MeasureTheory Real
open scoped RealInnerProductSpace

/-- The parameter record in the scaled coordinates. -/
def normalize (p : TermData) (μ : ℝ) (hμ : 0 < μ) : TermData where
  v := p.v
  H := p.H / μ ^ ((1 + p.v) / 2)
  V := p.V / μ
  vn := p.vn
  vu := p.vu
  hn := div_nonneg p.hn (by positivity)
  var := div_nonneg p.var hμ.le

variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def scaledValue (μ : ℝ) (f : X → ℝ) (x : X) := f (unscale μ x)
def scaledGrad (μ : ℝ) (g : X → X) (x : X) := (1 / √μ) • g (unscale μ x)

theorem normalized_data {f : X → ℝ} {a : X → X} {μ : ℝ} (p : TermData)
    (d : Data f a p.v p.H) (hμ : 0 < μ) :
    Data (scaledValue μ f) (scaledGrad μ a) (normalize p μ hμ).v (normalize p μ hμ).H :=
  d.rescale hμ

theorem pointwise_accuracy (A : Params) (u z : Pair X Y) :
    distance A (fromScaled A u) (fromScaled A z) ^ 2 =
      ‖u.fst - z.fst‖ ^ 2 + ‖u.snd - z.snd‖ ^ 2 := by
  rw [← distance_scaled, round_trip, round_trip, WithLp.prod_norm_eq_of_L2,
    Real.sq_sqrt (by positivity)]
  rfl

theorem input_accuracy (A : Params) (u z : Pair X Y) :
    distance A u (fromScaled A z) ^ 2 =
      ‖(toScaled A u).fst - z.fst‖ ^ 2 + ‖(toScaled A u).snd - z.snd‖ ^ 2 := by
  rw [← distance_scaled, round_trip, WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]
  rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem expected_accuracy (P : Measure Ω) (A : Params) (u : Ω → Pair X Y) (z : Pair X Y) :
    (∫ ω, distance A (fromScaled A (u ω)) (fromScaled A z) ^ 2 ∂P) =
      ∫ ω, ‖(u ω).fst - z.fst‖ ^ 2 + ‖(u ω).snd - z.snd‖ ^ 2 ∂P := by
  simp_rw [pointwise_accuracy]

def scaledTape (μ : ℝ) (o : Noisy.Tape Ω X) : Noisy.Tape Ω X :=
  fun j r ω ↦ scaledGrad μ (o j r ω)

theorem normalize_draws [CompleteSpace X] {H : ℕ → MeasurableSpace Ω}
    {k m : ℕ} {V μ : ℝ} {g : X → X} {o : Noisy.Tape Ω X}
    (hμ : 0 < μ) (d : Noisy.Draws P H k m V g o) :
    Noisy.Draws P H k m (V / μ) (scaledGrad μ g) (scaledTape μ o) := by
  refine ⟨d.positive, fun j hj ↦ ?_⟩
  obtain ⟨ℋ, h0, h1, h2, hd⟩ := d.observe j hj
  refine ⟨ℋ, h0, h1, h2, fun x hx r hr ↦ ?_⟩
  let y (ω : Ω) := unscale μ (x ω)
  have hy : StronglyMeasurable[H j] y := hx.const_smul _
  obtain ⟨ha, he, hi, hc, hv⟩ := hd y hy r hr
  let e (ω : Ω) := o j r ω (y ω) - g (y ω)
  let e' (ω : Ω) := scaledTape μ o j r ω (x ω) - scaledGrad μ g (x ω)
  have eq : e' = (1 / √μ) • e := by
    funext ω
    change (1 / √μ) • o j r ω (y ω) - (1 / √μ) • g (y ω) = (1 / √μ) • e ω
    rw [← smul_sub]
  have sq : (fun ω ↦ ‖e' ω‖ ^ 2) = μ⁻¹ • (fun ω ↦ ‖e ω‖ ^ 2) := by
    funext ω
    change ‖(1 / √μ) • o j r ω (y ω) - (1 / √μ) • g (y ω)‖ ^ 2 = μ⁻¹ * ‖e ω‖ ^ 2
    rw [sample_rescale hμ, div_eq_inv_mul]
  refine ⟨ha.const_smul _, show StronglyMeasurable[ℋ (r + 1)] e' by
    rw [eq]; exact he.const_smul _, ?_, ?_, ?_⟩
  · change Integrable (fun ω ↦ ‖e' ω‖ ^ 2) P
    rw [sq]
    exact hi.smul _
  · change P[e' | ℋ r] =ᵐ[P] 0
    rw [eq]
    refine (condExp_smul _ _ _).trans ?_
    change P[e | ℋ r] =ᵐ[P] 0 at hc
    filter_upwards [hc] with ω hω
    simp only [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]
  · change ∀ᵐ ω ∂P, (P[fun ω ↦ ‖e' ω‖ ^ 2 | ℋ r]) ω ≤ V / μ
    rw [sq]
    have h := condExp_smul (μ := P) μ⁻¹ (fun ω ↦ ‖e ω‖ ^ 2) (ℋ r)
    filter_upwards [h, hv] with ω hm hω
    rw [hm, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hω (by positivity)

end Saddle.Holder
