import Saddle.BatchedSequence
import Saddle.HolderProgram

/-!
A single increasing clock for the two-level solver in original coordinates.
The first block consumes positions [0,mₚ) in each step, the second consumes
[mₚ,mₚ+m_q). All subsequent positions start after the previous batches.
-/
noncomputable section
namespace Saddle.Noisy
open MeasureTheory Stochastic Holder Budgets Oracle

def clock (p q : TermData) (R : ℝ) (s : ℕ) :=
  samples p q p.V R s + samples p q q.V R s

def span (p q : TermData) (R : ℝ) (s : ℕ) :=
  let n := nScale p q (rad R s)
  batch p.V n (rad R s) + batch q.V n (rad R s)

theorem clock_next (p q : TermData) (R : ℝ) (s : ℕ) :
    clock p q R (s+1) = clock p q R s + steps (nScale p q (rad R s)) * span p q R s := by
  simp only [clock,samples,span,Finset.sum_range_succ,Nat.mul_add]
  omega

variable {Ω T U X Y : Type} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace T] [MeasurableSpace U]

def tapeX (p q : TermData) (R : ℝ) (a : ℕ → Ω → X → X) (s : ℕ) :=
  spaced a (clock p q R s) (span p q R s) 0

def tapeY (p q : TermData) (R : ℝ) (b : ℕ → Ω → Y → Y) (s : ℕ) :=
  spaced b (clock p q R s) (span p q R s) (batch p.V (nScale p q (rad R s)) (rad R s))

abbrev historyAt (p q : TermData) (R : ℝ) (H : ℕ → MeasurableSpace Ω) (s : ℕ) :=
  times H (clock p q R s) (span p q R s)

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {H : ℕ → MeasurableSpace Ω}
  {p q : TermData} {f : Remainder X p} {g : Remainder Y q}
  {ξ : ℕ → Ω → T} {η : ℕ → Ω → U} {a : X × T → X} {b : Y × U → Y}

/-- The hypothesis on the two tapes of Theorem 5.4 follows from the per-query
assumptions on the two physical response functions and fresh seeds. -/
theorem scheduled_samples (A : Params) (R : ℝ) (S : ℕ)
    (hm : Monotone H) (hu : ∀ n, H n ≤ mΩ)
    (ha : Fresh μ H a ξ f.grad p.V) (hb : Fresh μ H b η g.grad q.V) :
    let P := normalize p A.μx A.hx
    let Q := normalize q A.μy A.hy
    OriginalSamples A μ (historyAt P Q R H) f g R S
      (tapeX P Q R (Noisy.sequence a ξ)) (tapeY P Q R (Noisy.sequence b η)) := by
  intro P Q
  constructor
  · intro s _
    let n := nScale P Q (rad R s)
    let m := batch P.V n (rad R s)
    let l := batch Q.V n (rad R s)
    have h1 : 0 < m := Nat.zero_lt_one.trans_le (le_max_left _ _)
    have h2 : 0 < l := Nat.zero_lt_one.trans_le (le_max_left _ _)
    exact ⟨fun _ _ ↦ hu _,
      ha.batch hm hu (clock P Q R s) (steps n) (m+l) 0 m h1 (by omega),
      hb.batch hm hu (clock P Q R s) (steps n) (m+l) m l h2 le_rfl⟩
  · intro s _
    change H (clock P Q R s + steps (nScale P Q (rad R s)) * span P Q R s) ≤
      H (clock P Q R (s+1) + 0 * span P Q R (s+1))
    rw [zero_mul,add_zero,clock_next]

end Saddle.Noisy
