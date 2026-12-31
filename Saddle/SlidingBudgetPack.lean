import Saddle.SlidingBudgetBlocks

/-!
# Removing inactive affine pairs

A missing label denotes a single initial gradient call. The proof records both
the operator and the vector returned at every possible retained label.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Budgets Saddle.Holder MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {k : ℕ}

def kept (P : Component X) (F : Fin k → Component X) : Option (Fin k) → Prop
  | none => ¬P.Active
  | some i => F i = P

def offset (P : Component X) : Option (Fin k) → X
  | none => P.g 0
  | some _ => 0

/-- All the parameters consumed by the sorted recursion, with the original labels. -/
structure Packing (P Q K : Component X) where
  n : ℕ
  bound : n ≤ 3
  parts : Fin n → Component X
  x : Option (Fin n)
  y : Option (Fin n)
  g : Fin n
  enabled : ∀ i, (parts i).Active
  fst : kept P parts x
  snd : kept Q parts y
  cover : ∀ i, some i = x ∨ some i = y ∨ i = g
  gData : (parts g).data = K.data
  gM : (parts g).M = K.M
  gReply : ∀ u, (parts g).g u = K.g u + offset P x + offset Q y
  gOp : (parts g).Q = K.Q
  fn : ∀ u, (∑ i, (parts i).f u) = P.f u + Q.f u + K.f u
  op : ∀ u, (∑ i, (parts i).Q u) = K.Q u

/-- Exhaustive four cases. The last component always contains the exact operator. -/
def pack (P Q K : Component X) (hK : K.Active) (hp : ∀ u, P.Q u = 0)
    (hq : ∀ u, Q.Q u = 0) : Packing P Q K := by
  classical
  by_cases a : P.Active
  · by_cases b : Q.Active
    · refine ⟨3, le_rfl, ![P, Q, K], some 0, some 1, 2, ?_, rfl, rfl, ?_,
        rfl, rfl, ?_, rfl, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact a
        · exact b
        · exact hK
      · intro i; fin_cases i <;> decide
      · intro u; simp [offset]
      · intro u; simp [Fin.sum_univ_succ, add_assoc]
      · intro u; simp [Fin.sum_univ_succ, hp, hq]
    · refine ⟨2, by decide, ![P, absorb Q K b], some 0, none, 1, ?_, rfl, b, ?_,
        rfl, rfl, ?_, rfl, ?_, ?_⟩
      · intro i
        fin_cases i
        · exact a
        · exact hK
      · intro i; fin_cases i <;> decide
      · intro u; simp [offset, absorb]
      · intro u; simp [Fin.sum_univ_succ, absorb]; ring
      · intro u; simp [Fin.sum_univ_succ, absorb, hp]
  by_cases b : Q.Active
  · refine ⟨2, by decide, ![Q, absorb P K a], none, some 0, 1, ?_, a, rfl, ?_,
      rfl, rfl, ?_, rfl, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact b
      · exact hK
    · intro i; fin_cases i <;> decide
    · intro u; simp [offset, absorb]
    · intro u; simp [Fin.sum_univ_succ, absorb]; ring
    · intro u; simp [Fin.sum_univ_succ, absorb, hq]
  refine ⟨1, by decide, ![absorb Q (absorb P K a) b], none, none, 0, ?_, a, b, ?_,
    rfl, rfl, ?_, rfl, ?_, ?_⟩
  · intro i; fin_cases i; exact hK
  · intro i; fin_cases i; decide
  · intro u; rfl
  · intro u; simp [absorb]; ring
  · intro u; simp [absorb]

/-- At variance zero the actual oracle response equals the conditional mean
almost surely. In particular a single call supplies an inactive component's vector. -/
theorem noise_zero {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}
    {e : Ω → X} (h : Noisy.Noise μ m e 0) : e =ᵐ[μ] 0 := by
  have hi := (memLp_two_iff_integrable_sq_norm h.sq.aestronglyMeasurable).mp h.sq
  have hn : 0 ≤ (fun ω ↦ ‖e ω‖ ^ 2) := fun _ ↦ sq_nonneg _
  have he := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm h.variance (integral_nonneg hn))
  filter_upwards [he] with ω hω
  simpa using hω

end Saddle.Stochastic.Sliding
