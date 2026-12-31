import Saddle.SlideAlgorithm

/-!
# An oracle tree for each execution

Every node is a request for one sampled vector or one exact operator
evaluation. Both request types are indexed by sorted component position.
Continuation code sees only the returned vector. The interpreter counts each
request while evaluating the answer. The first operator value at a node is
reused for the final correction.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
variable {X Ω : Type*}

abbrev Output (X : Type*) := (ℕ → X) × X

inductive Tree (X : Type*) where
  | done (a : Output X)
  | ask (j t : ℕ) (x : X) (k : X → Tree X)
  | op (j : ℕ) (x : X) (k : X → Tree X)

namespace Tree

def thenDo (k : Output X → Tree X) : Tree X → Tree X
  | done a => k a
  | ask j t x f => ask j t x fun v ↦ thenDo k (f v)
  | op j x f => op j x fun v ↦ thenDo k (f v)

/-- Output and the number of both types of requests charged to component l. -/
def eval (source : Source Ω X) (Q : ℕ → X → X) (ω : Ω) (l : ℕ) :
    Tree X → Output X × ℕ × ℕ
  | done a => (a,0,0)
  | ask j t x f =>
    let z := eval source Q ω l (f (source j t ω x))
    (z.1,z.2.1 + (if l = j then 1 else 0),z.2.2)
  | op j x f =>
    let z := eval source Q ω l (f (Q j x))
    (z.1,z.2.1,z.2.2 + (if l = j then 1 else 0))

theorem eval_thenDo (s : Source Ω X) (Q : ℕ → X → X) (ω : Ω) (l : ℕ)
    (k : Output X → Tree X) (t : Tree X) :
    eval s Q ω l (thenDo k t) =
      let a := eval s Q ω l t
      let b := eval s Q ω l (k a.1)
      (b.1, b.2.1+a.2.1, b.2.2+a.2.2) := by
  induction t with
  | done a => simp [thenDo,eval]
  | ask j t x f ih => simp only [thenDo,eval,ih]; congr 2; omega
  | op j x f ih => simp only [thenDo,eval,ih]; congr 2; omega

end Tree

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]

abbrev Builder (X : Type*) := ℕ → ℝ → ℝ → ℝ → X → X → (ℕ → X) → Tree X

/-- Produce one level of adaptive requests. No function or operator values are
used in building the tree. -/
def requests (j : ℕ) (p : Pair X) (length : ℕ) (child : Builder X)
    (n : ℕ) (r b H : ℝ) (o a : X) (W : ℕ → X) : ℕ → Tree X
  | 0 => .done (W,W 0)
  | i+1 =>
    let prev := requests j p length child n r b H o a W i
    Tree.thenDo (fun z ↦
      let x := z.1 0
      let t := n + i * (1+length)
      let s := r*alpha i
      let η := stepSize p r b i
      let f := shift r (alpha i) o z.2
      Tree.ask j t (aff s f x) fun g ↦
      Tree.op j x fun q ↦
      Tree.thenDo (fun h ↦
        Tree.op j h.2 fun u ↦
        Tree.done ((fun k ↦ Nat.casesOn (motive := fun _ ↦ X) k
          (h.2 + η⁻¹ • (q-u)) h.1), mix (alpha i) h.2 z.2))
        (child (t+1) s (b*w p.T) (H+η) f (a + g + q - η • x) (fun k ↦ z.1 (k+1)))) prev

def build : List (Pair X) → ℕ → Builder X
  | [], _ => fun _ _ _ H _ a W ↦ Tree.done (W,(-H⁻¹) • a)
  | p :: ps, j => fun n r b H o a W ↦
    requests j p (work ps) (build ps (j+1)) n r b H o a W p.T

/-- Per-level call counts, with j the index of the first remaining component. -/
def charges : List (Pair X) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | p :: ps, j, l => p.T * ((if l = j then 1 else 0) + charges ps (j+1) l)

def Agrees (Q : ℕ → X → X) : List (Pair X) → ℕ → Prop
  | [], _ => True
  | p :: ps, j => Q j = p.Q ∧ Agrees Q ps (j+1)

end Saddle.Stochastic.Sliding
