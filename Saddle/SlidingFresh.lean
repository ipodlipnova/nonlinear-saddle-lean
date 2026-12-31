import Saddle.SlidingPhysical
import Saddle.SlideModelFresh
import Saddle.SlideMeter

/-! # Proposition 5.2 from physical fixed-query oracle data to actual bills -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Holder MeasureTheory Real
variable {X Y U V : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace U] [MeasurableSpace V]
variable {A : Params} {p q : TermData} {R ε : ℝ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℕ → MeasurableSpace Ω} {r : X × U → X} {t : Y × V → Y}
  {seed : ℕ → Ω → U} {seed' : ℕ → Ω → V}

set_option maxHeartbeats 1800000 in
/-- The restarted method uses the two fresh independent-sample oracles
and the exact joint oracle. The three bounds are simultaneous and pathwise.
All data in the hypotheses are in the original coordinates. -/
theorem proposition52_fresh (G : Raw X Y A) (f : Remainder X p) (g : Remainder Y q)
    (he : 0 < ε) (hr : ε < R) (u z : Energy.Pair X Y) (hz : SaddleAt (G.value f.val g.val) z)
    (hi : distance A u z ^ 2 ≤ R) (hF : Monotone F) (hF' : ∀ n, F n ≤ mΩ)
    (ha : Noisy.Fresh μ F r seed f.grad p.V) (hb : Noisy.Fresh μ F t seed' g.grad q.V) :
    let S := stages R ε
    let P := normalize p A.μx A.hx
    let Q := normalize q A.μy A.hy
    let L := blocks (Instance.link A) G.lift (normalized f A.hx) (normalized g A.hy)
    let a := scaleStream A.μx (Noisy.sequence r seed)
    let b := scaleStream A.μy (Noisy.sequence t seed')
    let v := toScaled A u
    let y := restarted L (he.trans hr) a b v S
    let x := fun ω ↦ fromScaled A (y ω)
    AEStronglyMeasurable[F (startTime L (he.trans hr) S)] x μ ∧
    Integrable (fun ω ↦ distance A (x ω) z ^ 2) μ ∧
    (∫ ω, distance A (x ω) z ^ 2 ∂μ) ≤ ε ∧
    ∀ ω, (sampled L (he.trans hr) a b v ω ε L.x : ℝ) ≤
        64 * factor * (S + order P R S + (p.V / A.μx) / ε) ∧
      (sampled L (he.trans hr) a b v ω ε L.y : ℝ) ≤
        64 * factor * (S + order Q R S + (q.V / A.μy) / ε) ∧
      (coupled L (he.trans hr) a b v ω ε : ℝ) ≤
        128 * factor *
          ((1 + max (A.Lxx / A.μx) (A.Lyy / A.μy) + A.Lxy / √(A.μx * A.μy)) * S) := by
  intro S P Q L a b v y x
  obtain ⟨hm, hint, hacc, hf, hg, hc⟩ :=
    proposition52_original G f g he hr u z hz hi hF hF' (ha.observed hF hF') (hb.observed hF hF')
  refine ⟨hm, hint, hacc, fun ω ↦ ?_⟩
  rw [sampled_correct, sampled_correct, coupled_correct]
  exact ⟨hf, hg, hc⟩

end Saddle.Stochastic.Sliding
