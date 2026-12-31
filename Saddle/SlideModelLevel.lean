import Saddle.SlidePair
import Saddle.SlideModelRate

/-! # Tuning one component and defining the analytic sum for the recursion -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open scoped RealInnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Partial sum of (95) with the previously accumulated product `A`. -/
def series (i : ℕ) (A : ℝ) (R : ℝ) : List (Pair X) → ℝ
  | [] => 0
  | p :: ps => k5 p.L p.τ p.M p.V p.d R (A * p.T) (i + 1) +
      series (i + 1) (A * p.T) R ps

/-- A component before choosing its position, scale and loop length. -/
structure Component (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  f : X → ℝ
  g : X → X
  Q : X → X
  data : TermData
  M : ℝ
  hm : 0 ≤ M
  model : Holder.Data f g data.v data.H
  monotone : ∀ y u, 0 ≤ ⟪Q y - Q u, y - u⟫
  lip : ∀ x y, ‖Q x - Q y‖ ≤ M * ‖x - y‖

def Component.Active (p : Component X) := 0 < p.data.H + p.M + p.data.V

def Component.tuned (p : Component X) (hp : p.Active) {T : ℕ} (hT : 0 < T)
    {t : ℝ} (ht : 0 < t) : Pair X where
  f := p.f
  g := p.g
  Q := p.Q
  L := slope p.data t
  τ := penalty p.data t
  M := p.M
  V := p.data.V
  d := tolerance p.data t
  T := T
  hL := slope_nn p.data ht
  ht := penalty_nn p.data ht
  hm := p.hm
  hv := p.data.var
  hd := tolerance_nn p.data ht
  hT := hT
  active := active p.data ht p.hm hp
  silent := by
    intro he
    exact p.data.var.eq_or_lt.elim Eq.symm fun hv ↦ (penalty_pos _ ht hv).ne' he |>.elim
  lower := fun u v ↦ p.model.lower v u
  upper := fun y v ↦ optimized_upper p.model ht v y
  monotone := p.monotone
  lip := p.lip

end Saddle.Stochastic.Sliding
