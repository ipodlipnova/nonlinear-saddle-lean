import Saddle.SlideMoments
import Saddle.SlideClock

/-!
# Execution relation for recursive sliding

The state of a loop is the prefix quadratic, the affine query transform,
a vector of warm starts for all remaining levels, and the current average.
The two premises in the step constructor are the previous loop prefix and
the inner run. Only the local oracle contract refers to probability.
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
open MeasureTheory
variable {X Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [mΩ : MeasurableSpace Ω]

/-- At each call, both the current warm start and the transformed query are
predictable in the pre-call history. The sampled error follows the same centered
second-moment contract as in the two-level solver. -/
structure Draw (μ : Measure Ω) (p : Pair X) (x q e : Ω → X) : Prop where
  valid : ∃ m : MeasurableSpace Ω, m ≤ mΩ ∧ AEStronglyMeasurable[m] x μ ∧
    AEStronglyMeasurable[m] q μ ∧ AEStronglyMeasurable[m] (fun ω ↦ p.g (q ω)) μ ∧
    Noisy.Noise (mΩ := mΩ) μ m e p.V

def horizon : List (Pair X) → ℕ
  | [] => 0
  | p :: _ => p.T

def head (V : Ω → ℕ → X) := fun ω ↦ V ω 0
def drop (V : Ω → ℕ → X) := fun ω i ↦ V ω (i+1)
def join (x : Ω → X) (V : Ω → ℕ → X) := fun ω (j : ℕ) ↦
  Nat.casesOn (motive := fun _ ↦ X) j (x ω) (V ω)

def stepSize (p : Pair X) (r b : ℝ) (i : ℕ) := r * alpha i * p.gain b

/-- Nodes are exactly quadratic minimization, zero iterations of a level,
or one more iteration after its recursively resolved subproblem. -/
inductive Exec (μ : Measure Ω) : List (Pair X) → ℕ → ℝ → ℝ → ℝ →
    (Ω → X) → (Ω → X) → (Ω → ℕ → X) → (Ω → ℕ → X) → (Ω → X) → Prop where
  | leaf {r b H : ℝ} {o a : Ω → X} {W : Ω → ℕ → X} (hh : 0 < H) :
      Exec μ [] 0 r b H o a W W (fun ω ↦ (-H⁻¹) • a ω)
  | start {r b H : ℝ} {p : Pair X} {ps : List (Pair X)} {o a : Ω → X} {W : Ω → ℕ → X} :
      Exec μ (p::ps) 0 r b H o a W W (head W)
  | step {r b H : ℝ} {p : Pair X} {ps : List (Pair X)} {o a : Ω → X}
      {W V D : Ω → ℕ → X} {m e y : Ω → X} {i : ℕ}
      (hi : i < p.T)
      (prev : Exec μ (p::ps) i r b H o a W V m)
      (draw : Draw μ p (head V)
        (fun ω ↦ aff (r*alpha i) (shift r (alpha i) (o ω) (m ω)) (V ω 0)) e)
      (child : Exec μ ps (horizon ps) (r*alpha i) (b*w p.T) (H+stepSize p r b i)
        (fun ω ↦ shift r (alpha i) (o ω) (m ω))
        (fun ω ↦ push p (r*alpha i) (stepSize p r b i)
          (shift r (alpha i) (o ω) (m ω)) (a ω) (V ω 0) (e ω)) (drop V) D y) :
      Exec μ (p::ps) (i+1) r b H o a W
        (join (fun ω ↦ correct p (stepSize p r b i) (V ω 0) (y ω)) D)
        (fun ω ↦ mix (alpha i) (y ω) (m ω))

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

def Warm (μ : Measure Ω) (W : Ω → ℕ → X) := ∀ j, MemLp (fun ω ↦ W ω j) 2 μ

theorem Exec.moments {ps : List (Pair X)} {i : ℕ} {r b H : ℝ}
    {o a y : Ω → X} {W D : Ω → ℕ → X} (h : Exec μ ps i r b H o a W D y)
    (ho : MemLp o 2 μ) (ha : MemLp a 2 μ) (hw : Warm μ W) :
    Warm μ D ∧ MemLp y 2 μ := by
  induction h with
  | leaf hh => exact ⟨hw,ha.const_smul _⟩
  | start => exact ⟨hw,hw 0⟩
  | @step r b H p ps o a W V D m e y i hi prev draw child ih1 ih2 =>
    obtain ⟨hv,hm⟩ := ih1 ho ha hw
    obtain ⟨f, hf, _, _, hg, hn⟩ := draw.valid
    have hs : MemLp (fun ω ↦ shift r (alpha i) (o ω) (m ω)) 2 μ :=
      ((hm.const_smul (1-alpha i)).const_smul r).add ho
    have hq : MemLp (fun ω ↦ aff (r*alpha i) (shift r (alpha i) (o ω) (m ω))
        (V ω 0)) 2 μ := ((hv 0).const_smul (r*alpha i)).add hs
    let : MeasurableSpace Ω := mΩ
    have hp := p.g_mem hq (hg.mono hf)
    have hQ := p.q_mem (hv 0)
    obtain ⟨hD,hy⟩ := ih2 hs (((ha.add (hp.add hn.sq)).add hQ).sub
      ((hv 0).const_smul (stepSize p r b i))) (fun j ↦ hv (j+1))
    refine ⟨?_,(hy.const_smul (alpha i)).add (hm.const_smul (1-alpha i))⟩
    intro j
    cases j with
    | zero => exact hy.add ((hQ.sub (p.q_mem hy)).const_smul (stepSize p r b i)⁻¹)
    | succ j => exact hD j

end Saddle.Stochastic.Sliding
