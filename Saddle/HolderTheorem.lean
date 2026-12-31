import Saddle.HolderProgram

/-!
# Theorem 5.4 with original coordinates, including the two possible block orders
-/
noncomputable section
namespace Saddle.Holder
open Saddle.Energy Saddle.Oracle Saddle.Stochastic Saddle.Budgets
open Saddle.Noisy (Tape)
open MeasureTheory Real

variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
variable {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {R ε : ℝ}

set_option maxHeartbeats 1300000 in
/-- Uniform program chosen before the coupling and both oracle streams. The two
variance bounds in the hypothesis are in physical units. The same run attains
the weighted accuracy and all three cost bounds. -/
theorem theorem54_original (X Y : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [FiniteDimensional ℝ Y]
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
        (H : ℕ → ℕ → MeasurableSpace Ω) (a : ℕ → Tape Ω X)
        (b : ℕ → Tape Ω Y) (u z : Pair X Y),
        SaddleAt (w.value f.val g.val) z → distance A u z ^ 2 ≤ R →
        OriginalSamples A μ H f g R S a b →
        let o := Instance.oracle A w.lift
        let l := scaledSamples A.μx a
        let r := scaledSamples A.μy b
        let v := scaledInput (Ω := Ω) A u
        let x := output P Q R B o l r v S
        Integrable (fun ω ↦ distance A (returned A x ω) z ^ 2) μ ∧
        (∫ ω, distance A (returned A x ω) z ^ 2 ∂μ) ≤ ε ∧
        ∀ ω i, (cost P Q R S B o l r v ω i : ℝ) ≤
          constant * (T * √(1 + min M N) + S * target M N c) * price 2 i := by
  intro S P Q M N c T
  have hG := Trace.Separate.readG (X := X) (Y := Y) A
  obtain ⟨B, ht, hp, hq, hb⟩ := theorem54 (μ := μ) hG P Q he hr
  refine ⟨B, ht, hp, hq, ?_⟩
  intro w f g H a b u z hz hu hd o l r v x
  obtain ⟨z', hz', _⟩ := solution_exists (Instance.link A) w.lift
    (normalized f A.hx).data.lower (normalized g A.hy).data.lower
  have heq : z = fromScaled A z' :=
    (w.original_strict (p := f.val) (q := g.val) hz').unique.2 z hz
  rw [heq] at hu ⊢
  obtain ⟨h, hc⟩ := hb w.lift (normalized f A.hx) (normalized g A.hy) z' H l r v hz'
    w.continuous hd.normalized_draws (scaled_ok A u z' (H 0 0) hu)
  refine ⟨?_, returned_accuracy A x z' h, hc⟩
  simp_rw [returned, pointwise_accuracy]
  exact h.2.1

end Saddle.Holder
