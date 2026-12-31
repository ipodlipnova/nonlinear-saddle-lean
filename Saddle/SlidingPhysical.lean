import Saddle.SlidingExecution
import Saddle.SlidingOriginal

/-! # Proposition 5.2 in physical coordinates, with the two original streams -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Holder Saddle.Normalization MeasureTheory Real
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {A : Params} {p q : TermData} {R ε : ℝ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {F : ℕ → MeasurableSpace Ω} {a : Stream Ω X} {b : Stream Ω Y}

def scaleStream (m : ℝ) (a : Stream Ω X) : Stream Ω X :=
  fun n ω ↦ scaledGrad m (a n ω)

theorem Observed.normalize {V m : ℝ} {s : X → X} (h : Observed μ F a s V) (hm : 0 < m) :
    Observed μ F (scaleStream m a) (scaledGrad m s) (V / m) := by
  intro n x hx
  let y (ω : Ω) := unscale m (x ω)
  have hy : AEStronglyMeasurable[F n] y μ := hx.const_smul _
  obtain ⟨hg, hs, hd⟩ := h n y hy
  let e (ω : Ω) := a n ω (y ω) - s (y ω)
  have eq : (fun ω ↦ scaleStream m a n ω (x ω) - scaledGrad m s (x ω)) = (1 / √m) • e := by
    funext ω
    change (1 / √m) • a n ω (y ω) - (1 / √m) • s (y ω) = (1 / √m) • e ω
    rw [← smul_sub]
  refine ⟨hg.const_smul _, hs.const_smul _, ?_⟩
  rw [eq]
  refine ⟨hd.sq.const_smul _, ?_, ?_⟩
  · apply (condExp_smul _ _ _).trans
    have hc : μ[e | F n] =ᵐ[μ] 0 := hd.mean
    filter_upwards [hc] with ω hω
    simp only [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]
  · simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
      Real.sq_sqrt hm.le, one_pow]
    rw [integral_const_mul, one_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hd.variance (by positivity)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [IsProbabilityMeasure μ]

set_option maxHeartbeats 1600000 in
/-- Both sample streams are supplied in physical coordinates. The algorithm
computes its own adapted iterates and returns the inverse-scaled product. -/
theorem proposition52_original (G : Raw X Y A) (f : Remainder X p) (g : Remainder Y q)
    (he : 0 < ε) (hr : ε < R) (u z : Energy.Pair X Y) (hz : SaddleAt (G.value f.val g.val) z)
    (hi : distance A u z ^ 2 ≤ R) (hF : Monotone F) (hF' : ∀ t, F t ≤ mΩ)
    (ha : Observed μ F a f.grad p.V) (hb : Observed μ F b g.grad q.V) :
    let S := stages R ε
    let P := normalize p A.μx A.hx
    let Q := normalize q A.μy A.hy
    let L := blocks (Instance.link A) G.lift (normalized f A.hx) (normalized g A.hy)
    let y := restarted L (he.trans hr) (scaleStream A.μx a) (scaleStream A.μy b) (toScaled A u) S
    let x := fun ω ↦ fromScaled A (y ω)
    AEStronglyMeasurable[F (startTime L (he.trans hr) S)] x μ ∧
    Integrable (fun ω ↦ distance A (x ω) z ^ 2) μ ∧
    (∫ ω, distance A (x ω) z ^ 2 ∂μ) ≤ ε ∧
    (fCost L R ε : ℝ) ≤ 64 * factor * (S + order P R S + (p.V / A.μx) / ε) ∧
    (gCost L R ε : ℝ) ≤ 64 * factor * (S + order Q R S + (q.V / A.μy) / ε) ∧
    (jointCost L R ε : ℝ) ≤ 128 * factor *
      ((1 + max (A.Lxx / A.μx) (A.Lyy / A.μy) + A.Lxy / √(A.μx * A.μy)) * S) := by
  intro S P Q L y x
  obtain ⟨h, hm⟩ := restart_run L (he.trans hr) (toScaled A u) hF hF'
    (ha.normalize A.hx) (hb.normalize A.hy) S
  refine ⟨?_, ?_, sliding52_original G f g he hr u z hz hi _ rfl h⟩
  · have hc : Continuous (fromScaled (X := X) (Y := Y) A) := by
      unfold fromScaled unscale pair
      fun_prop
    exact hc.comp_aestronglyMeasurable hm
  obtain ⟨z', hz', _⟩ := solution_exists (Instance.link A) G.lift
    (normalized f A.hx).data.lower (normalized g A.hy).data.lower
  have heq : z = fromScaled A z' :=
    (G.original_strict (p := f.val) (q := g.val) hz').unique.2 z hz
  rw [heq, ← distance_scaled, round_trip] at hi
  rw [heq]
  simp_rw [x, ← distance_scaled, round_trip]
  have hy : MemLp y 2 μ := (sliding_accuracy L he hr hz' h (memLp_const (toScaled A u))
    (show (∫ _ : Ω, ‖toScaled A u - z'‖ ^ 2 ∂μ) ≤ R by simpa using hi)).1
  have hsub : MemLp (fun ω ↦ y ω - z') 2 μ := hy.sub (memLp_const z')
  exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub

end Saddle.Stochastic.Sliding
