import Saddle.BatchedFresh

/-! Independent seeds at deterministic positions are enough for both methods.
All integration assumptions on the oracle itself are for fixed inputs only. -/
noncomputable section
namespace Saddle.Noisy
open MeasureTheory ProbabilityTheory

variable {Ω T X : Type} [mΩ : MeasurableSpace Ω] [mT : MeasurableSpace T]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure Ω} {H : ℕ → MeasurableSpace Ω} {seed : ℕ → Ω → T}
  {R : X × T → X} {g : X → X} {V : ℝ}

/-- The seed at position n is fresh relative to the information available
before that position. No independence of the *queries* is imposed. -/
structure Fresh (μ : Measure Ω) (H : ℕ → MeasurableSpace Ω) (R : X × T → X)
    (seed : ℕ → Ω → T) (g : X → X) (V : ℝ) : Prop where
  response : StronglyMeasurable R
  gradient : StronglyMeasurable g
  adapted : ∀ n, Measurable[H (n+1)] (seed n)
  independent : ∀ n, Indep (H n) (mT.comap (seed n)) μ
  finite : ∀ n x, Integrable (fun t ↦ ‖R (x, t) - g x‖ ^ 2) (μ.map (seed n))
  mean : ∀ n x, (∫ t, R (x, t) - g x ∂μ.map (seed n)) = 0
  variance : ∀ n x, (∫ t, ‖R (x, t) - g x‖ ^ 2 ∂μ.map (seed n)) ≤ V

def sequence (R : X × T → X) (seed : ℕ → Ω → T) (n : ℕ) (ω : Ω) (x : X) :=
  R (x, seed n ω)

/-- A batch beginning at a fixed offset within each outer iteration. -/
def spaced (a : ℕ → Ω → X → X) (n width offset : ℕ) : Tape Ω X :=
  fun i r ↦ a (n + i * width + offset + r)

abbrev times (H : ℕ → MeasurableSpace Ω) (n width : ℕ) :=
  fun i ↦ H (n + i * width)

variable [CompleteSpace X] [IsProbabilityMeasure μ]

theorem Fresh.batch (h : Fresh μ H R seed g V) (hm : Monotone H) (hu : ∀ n, H n ≤ mΩ)
    (n k width offset M : ℕ) (hM : 0 < M) (ho : offset + M ≤ width) :
    Draws μ (times H n width) k M V g (spaced (sequence R seed) n width offset) := by
  refine Draws.of_fresh (seed := fun i r ↦ seed (n + i * width + offset + r))
    hM (fun _ _ ↦ hu _) h.response h.gradient ?_ ?_ ?_ ?_
  · intro j _
    refine ⟨fun r ↦ H (n + j * width + offset + r), hm ?_, fun r _ ↦ hm ?_,
      fun r hr ↦ hm ?_,fun r _ ↦ ⟨h.adapted _,h.independent _⟩⟩
    · omega
    · omega
    · rw [Nat.succ_mul]
      omega
  · exact fun _ _ _ _ ↦ h.finite _
  · exact fun _ _ _ _ ↦ h.mean _
  · exact fun _ _ _ _ ↦ h.variance _

end Saddle.Noisy
