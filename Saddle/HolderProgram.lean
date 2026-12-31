import Saddle.HolderOriginal
import Saddle.TraceClass
import Saddle.TwoLevelOrder

/-!
# Algorithm 4 in physical coordinates

A sample in the original coordinates is charged exactly once. Each scaled error uses
the original filtration. Only the coupling label can appear in the exact program.
-/
noncomputable section
namespace Saddle.Holder
open Saddle.Energy Saddle.Oracle Saddle.Normalization Saddle.Stochastic Saddle.Budgets
open Saddle.Noisy (Tape Draws)
open MeasureTheory Real

variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {A : Params} {p q : TermData} {u : X} {R ε : ℝ}

theorem Raw.continuous (w : Raw X Y A) (i : Oracle.Id) :
    Continuous (Instance.oracle A w.lift i) := by
  fin_cases i
  · change Continuous (fun z : Pair X Y ↦ pair (A.μx • z.fst) (0 : Y))
    unfold pair
    fun_prop
  · change Continuous (fun z : Pair X Y ↦ pair (0 : X) (A.μy • z.snd))
    unfold pair
    fun_prop
  · change Continuous (fun z : Pair X Y ↦ pair (w.gx z.fst z.snd) (w.gy z.fst z.snd))
    have hh : Continuous (fun z : Pair X Y ↦ (z.fst, z.snd)) := by fun_prop
    have hx : Continuous (fun z : Pair X Y ↦ w.gx z.fst z.snd) :=
      (blocks_continuous w.lip_x).comp hh
    have hy : Continuous (fun z : Pair X Y ↦ w.gy z.fst z.snd) :=
      (blocks_continuous w.lip_y).comp hh
    unfold pair
    fun_prop

def normalized (f : Remainder X p) {m : ℝ} (hm : 0 < m) :
    Remainder X (normalize p m hm) where
  val := scaledValue m f.val
  grad := scaledGrad m f.grad
  data := normalized_data p f.data hm

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {H : ℕ → ℕ → MeasurableSpace Ω} {a : ℕ → Tape Ω X} {b : ℕ → Tape Ω Y}
  {f : Remainder X p} {g : Remainder Y q} {S : ℕ}

/-- Only original-gradient calls in the two finite sampling budgets are constrained. -/
structure OriginalSamples (A : Params) (μ : Measure Ω) (H : ℕ → ℕ → MeasurableSpace Ω)
    (f : Remainder X p) (g : Remainder Y q) (R : ℝ) (S : ℕ)
    (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) : Prop where
  draws : ∀ s < S,
    let r := rad R s
    let n := nScale (normalize p A.μx A.hx) (normalize q A.μy A.hy) r
    (∀ i ≤ steps n, H s i ≤ mΩ) ∧
    Draws μ (H s) (steps n) (batch (p.V / A.μx) n r) p.V f.grad (a s) ∧
    Draws μ (H s) (steps n) (batch (q.V / A.μy) n r) q.V g.grad (b s)
  history : ∀ s < S,
    H s (steps (nScale (normalize p A.μx A.hx) (normalize q A.μy A.hy) (rad R s))) ≤ H (s+1) 0

def scaledSamples (m : ℝ) (a : ℕ → Tape Ω X) (s : ℕ) := scaledTape m (a s)

theorem OriginalSamples.normalized_draws (h : OriginalSamples A μ H f g R S a b) :
    Samples μ H (normalized f A.hx) (normalized g A.hy) R S
      (scaledSamples A.μx a) (scaledSamples A.μy b) := by
  refine ⟨?_, h.history⟩
  intro s hs
  obtain ⟨hl, ha, hb⟩ := h.draws s hs
  exact ⟨hl, normalize_draws A.hx ha, normalize_draws A.hy hb⟩

def scaledInput (A : Params) (u : Pair X Y) : Ω → X × Y :=
  fun _ ↦ ((toScaled A u).fst, (toScaled A u).snd)

def returned (A : Params) (u : Ω → X × Y) (ω : Ω) :=
  fromScaled A (pair (u ω).1 (u ω).2)

variable [IsProbabilityMeasure μ]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem scaled_ok (A : Params) (u z : Pair X Y) (m : MeasurableSpace Ω)
    (hi : distance A u (fromScaled A z) ^ 2 ≤ R) :
    Ok (mΩ := mΩ) μ m z R (scaledInput A u) := by
  rw [input_accuracy] at hi
  refine ⟨stronglyMeasurable_const, ?_, ?_⟩
  · exact integrable_const (‖(toScaled A u).fst - z.fst‖ ^ 2 + ‖(toScaled A u).snd - z.snd‖ ^ 2)
  · simp [risk, scaledInput]
    exact hi

omit [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure μ] in
theorem returned_accuracy (A : Params) (u : Ω → X × Y) (z : Pair X Y)
    {m : MeasurableSpace Ω} (h : Ok (mΩ := mΩ) μ m z ε u) :
    (∫ ω, distance A (returned A u ω) (fromScaled A z) ^ 2 ∂μ) ≤ ε := by
  simp_rw [returned, pointwise_accuracy]
  exact h.2.2

end Saddle.Holder
