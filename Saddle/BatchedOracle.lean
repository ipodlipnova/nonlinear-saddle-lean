import Saddle.HolderTheorem
import Saddle.BatchedSchedule

/-! Theorem 5.4 from the fixed-input, independent-seed oracle specification. -/
noncomputable section
namespace Saddle.Holder
open Saddle.Energy Saddle.Oracle Saddle.Stochastic Saddle.Budgets
open MeasureTheory Real

variable {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {R ε : ℝ}

set_option maxHeartbeats 1300000 in
/-- The same method works for every pair of physical response functions and every
joint stream of seeds satisfying the freshness conditions. Its two deterministic
sample counts specify the end of the clock. -/
theorem theorem54_fresh (X Y : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (A : Params) (p q : TermData) (he : 0 < ε) (hr : ε < R) :
    let S := stages R ε
    let P := normalize p A.μx A.hx
    let Q := normalize q A.μy A.hy
    let M := A.Lxx / A.μx
    let N := A.Lyy / A.μy
    let c := A.Lxy / √(A.μx * A.μy)
    let T := work P Q R S
    ∃ B : Method (Pair X Y) X Y,
      T ≤ S + 200 * (order P R S + order Q R S) ∧
      (samples P Q P.V R S : ℝ) ≤ 33 * T + 1600 * (p.V / A.μx) / ε ∧
      (samples P Q Q.V R S : ℝ) ≤ 33 * T + 1600 * (q.V / A.μy) / ε ∧
      ∀ (w : Raw X Y A) (f : Remainder X p) (g : Remainder Y q)
        (E D : Type) [MeasurableSpace E] [MeasurableSpace D]
        (H : ℕ → MeasurableSpace Ω) (a : X × E → X) (b : Y × D → Y)
        (ξ : ℕ → Ω → E) (η : ℕ → Ω → D) (u z : Pair X Y),
        SaddleAt (w.value f.val g.val) z → distance A u z ^ 2 ≤ R →
        Monotone H → (∀ n, H n ≤ mΩ) →
        Noisy.Fresh μ H a ξ f.grad p.V → Noisy.Fresh μ H b η g.grad q.V →
        let o := Instance.oracle A w.lift
        let l := scaledSamples A.μx (Noisy.tapeX P Q R (Noisy.sequence a ξ))
        let r := scaledSamples A.μy (Noisy.tapeY P Q R (Noisy.sequence b η))
        let v := scaledInput (Ω := Ω) A u
        let x := output P Q R B o l r v S
        Integrable (fun ω ↦ distance A (returned A x ω) z ^ 2) μ ∧
        (∫ ω, distance A (returned A x ω) z ^ 2 ∂μ) ≤ ε ∧
        ∀ ω i, (cost P Q R S B o l r v ω i : ℝ) ≤
          constant * (T * √(1 + min M N) + S * target M N c) * price 2 i := by
  intro S P Q M N c T
  obtain ⟨B, ht, hp, hq, hb⟩ := theorem54_original μ X Y A p q he hr
  refine ⟨B, ht, hp, hq, ?_⟩
  intro w f g E D _ _ H a b ξ η u z hz hu hm hH h1 h2
  exact hb w f g _ _ _ u z hz hu
    (Noisy.scheduled_samples (f := f) (g := g) A R S hm hH h1 h2)

end Saddle.Holder
