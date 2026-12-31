import Saddle.Interior

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Saddle.Hard.Axis
open scoped ENNReal
variable {B : Shape} {A : Params}
variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]

/-- No termination assumption. All three rules are defined even on impossible transcripts. -/
structure Rules (d : ℕ) where
  ask : History (V d) → Pt d
  halt : History (V d) → Bool
  out : History (V d) → Pt d

abbrev Access (d : ℕ) := Pt d → ℝ × Pt d
def fullInfo (w : Full (V d) (V d) B) : Access d :=
  fun z ↦ (w.F z.fst z.snd,w.reply z)

namespace Rules
variable (p : Rules d) (O : Access d)

def logbook : ℕ → History (V d)
  | 0 => []
  | t+1 =>
    let l := logbook t
    let z := p.ask l
    (z,O z) :: l

theorem actual (w : Full (V d) (V d) B) (t : ℕ) :
    p.logbook (fullInfo w) t = observations w p.ask t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [logbook,ih,observations];rfl

theorem earlier {n t : ℕ} (ht : n ≤ t) :
    (p.logbook O t).drop (t-n) = p.logbook O n := by
  induction t with
  | zero => simp [show n = 0 by omega]
  | succ t ih =>
    by_cases h : n = t+1
    · simp [h]
    rw [show t+1-n = (t-n)+1 by omega,logbook,List.drop_succ_cons]
    exact ih (by omega)

def first (n : ℕ) :=
  p.halt (p.logbook O n) = true ∧ ∀ j < n, p.halt (p.logbook O j) = false

def predict (t : ℕ) (l : History (V d)) : Pt d := by
  classical
  exact if h : ∃ n : ℕ, n ≤ t ∧ p.halt (l.drop (t-n)) = true then
    p.out (l.drop (t-Nat.find h)) else 0

theorem predict_eq {n t : ℕ} (hn : p.first O n) (ht : n ≤ t) :
    p.predict t (p.logbook O t) = p.out (p.logbook O n) := by
  classical
  have h : ∃ i : ℕ, i ≤ t ∧ p.halt ((p.logbook O t).drop (t-i)) = true :=
    ⟨n,ht,by rw [earlier p O ht];exact hn.1⟩
  have he : Nat.find h = n := by
    refine le_antisymm (Nat.find_min' h ⟨ht,by rw [earlier p O ht];exact hn.1⟩) ?_
    by_contra! hh
    obtain ⟨hu,hv⟩ := Nat.find_spec h
    rw [earlier p O hu,hn.2 _ hh] at hv
    contradiction
  rw [predict,dif_pos h,he,earlier p O ht]

end Rules

/-- N is a measurable version of the first stop. On a null set it may be arbitrary. -/
def Succeeds (P : Ω → Rules d) (σ : Measure Ω) (O : Access d) (N : Ω → ℕ)
    (ρ : Pt d → ℝ) (r : ℝ) :=
  let e := fun ω ↦ ρ ((P ω).out ((P ω).logbook O (N ω)))
  Measurable N ∧ Measurable e ∧ (∀ᵐ ω ∂σ, (P ω).first O (N ω)) ∧ Stopping.MeetsOne σ r e

end Sample
end Saddle.Hard
