import Saddle.SlideRate

/-!
# The actual depth-first recursive solver

A source is addressed by component index, absolute sample time, sample path
and query point. In particular it need not know any future query. The code
only calls a sampled vector source and evaluates the monotone operators.
The quadratic prefix is accumulated in two variables, its linear coefficient
and its curvature.
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
open MeasureTheory
variable {X Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

abbrev Source (Ω X : Type*) := ℕ → ℕ → Ω → X → X

/-- Number of sampled vectors in a complete call, in depth-first order. -/
def work : List (Pair X) → ℕ
  | [] => 0
  | p :: ps => p.T * (1 + work ps)

abbrev Solver (Ω X : Type*) :=
  ℕ → ℝ → ℝ → ℝ → (Ω → X) → (Ω → X) → (Ω → ℕ → X) →
    (Ω → ℕ → X) × (Ω → X)

/-- One level, for the indicated number of completed iterations. The length
of every child subtree is fixed before sampling. -/
def iterate (source : Source Ω X) (j : ℕ) (p : Pair X) (length : ℕ) (child : Solver Ω X)
    (n : ℕ) (r b H : ℝ) (o a : Ω → X) (W : Ω → ℕ → X) :
    ℕ → (Ω → ℕ → X) × (Ω → X)
  | 0 => (W, head W)
  | i+1 =>
    let prev := iterate source j p length child n r b H o a W i
    let V := prev.1
    let m := prev.2
    let t := n + i * (1+length)
    let s := r*alpha i
    let η := stepSize p r b i
    let f := fun ω ↦ shift r (alpha i) (o ω) (m ω)
    let A := fun ω ↦ a ω + source j t ω (aff s (f ω) (V ω 0)) +
      p.Q (V ω 0) - η • V ω 0
    let inner := child (t+1) s (b*w p.T) (H+η) f A (drop V)
    let y := inner.2
    (join (fun ω ↦ correct p η (V ω 0) (y ω)) inner.1,
      fun ω ↦ mix (alpha i) (y ω) (m ω))

/-- The subroutine receives, in order, the initial clock, accumulated affine
scale, inverse terminal scale, prefix curvature, offset, linear term and starts. -/
def solve (source : Source Ω X) : List (Pair X) → ℕ → Solver Ω X
  | [], _ => fun _ _ _ H _ a W ↦ (W, fun ω ↦ (-H⁻¹) • a ω)
  | p :: ps, j => fun n r b H o a W ↦
    iterate source j p (work ps) (solve source ps (j+1)) n r b H o a W p.T

/-- Full output with all levels initialized at the same input. -/
def slide (source : Source Ω X) (ps : List (Pair X)) (n : ℕ) (x : Ω → X) : Ω → X :=
  (solve source ps 0 n 1 1 0 0 0 (fun ω _ ↦ x ω)).2

variable [mΩ : MeasurableSpace Ω]

/-- History and oracle contract. The call at time n can reveal information
by time n+1 and has the prescribed conditional first and second moments.
The moment bound used in the proof is its unconditional consequence. -/
structure Law (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω) (source : Source Ω X)
    (j : ℕ) (p : Pair X) : Prop where
  query : ∀ (n : ℕ) (q : Ω → X), AEStronglyMeasurable[F n] q μ →
    AEStronglyMeasurable[F n] (fun ω ↦ p.g (q ω)) μ ∧
    AEStronglyMeasurable[F (n+1)] (fun ω ↦ source j n ω (q ω)) μ ∧
    Noisy.Noise μ (F n) (fun ω ↦ source j n ω (q ω) - p.g (q ω)) p.V

def Laws (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω) (source : Source Ω X) :
    List (Pair X) → ℕ → Prop
  | [], _ => True
  | p :: ps, j => Law μ F source j p ∧ Laws μ F source ps (j+1)

def Known (μ : Measure Ω) (f : MeasurableSpace Ω) (V : Ω → ℕ → X) :=
  ∀ i, AEStronglyMeasurable[f] (fun ω ↦ V ω i) μ

/-- An execution of a solver starts from predictable data and reveals its
output and every warm start at the promised completion time. -/
def Valid (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω) (ps : List (Pair X))
    (depth calls : ℕ) (alg : Solver Ω X) : Prop :=
  ∀ n r b H o a W, 0 < r → 0 < b → 0 ≤ H → (ps = [] → 0 < H) →
    AEStronglyMeasurable[F n] o μ → AEStronglyMeasurable[F n] a μ → Known μ (F n) W →
    let z := alg n r b H o a W
    Exec μ ps depth r b H o a W z.1 z.2 ∧
      Known μ (F (n+calls)) z.1 ∧ AEStronglyMeasurable[F (n+calls)] z.2 μ

end Saddle.Stochastic.Sliding
