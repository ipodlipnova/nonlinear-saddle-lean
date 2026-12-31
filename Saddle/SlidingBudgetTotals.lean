import Saddle.SlidingBudgetGap

/-! # The three separate bills, including the single calls for absorbed pairs -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Holder MeasureTheory Finset
open scoped RealInnerProductSpace
variable {W U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System W U} {M N c R ε : ℝ} {D : Bill}
variable {p q : TermData} {G : Link O X Y M N c D} {w : W}
  {f : Remainder X p} {g : Remainder Y q} {k : ℕ}

def objectiveCalls (F : Fin k → Component X) (R ε : ℝ) : Option (Fin k) → ℕ
  | none => 1
  | some i => total (pars F) (opLip F) R ε i

def fCost (L : Layout G w f g) (R ε : ℝ) := objectiveCalls L.parts R ε L.x
def gCost (L : Layout G w f g) (R ε : ℝ) := objectiveCalls L.parts R ε L.y
def jointCost (L : Layout G w f g) (R ε : ℝ) :=
  2 * total (pars L.parts) (opLip L.parts) R ε L.g

theorem stages_pos (he : 0 < ε) (hr : ε < R) : 0 < stages R ε := by
  by_contra! h
  have hb := (last_radius he hr).1
  rw [Nat.eq_zero_of_le_zero h, rad, pow_zero, div_one] at hb
  exact hr.not_ge hb

theorem kept_cost (he : 0 < ε) (hr : ε < R) {F : Fin k → Component X}
    {P : Component X} {j : Option (Fin k)} (hk : kept P F j) (hm : P.M = 0) :
    (objectiveCalls F R ε j : ℝ) ≤ 64 * factor *
      (stages R ε + order P.data R (stages R ε) + P.data.V / ε) := by
  cases j with
  | none =>
    have hs : (1 : ℝ) ≤ stages R ε := by exact_mod_cast (stages_pos he hr)
    have ho : 0 ≤ order P.data R (stages R ε) :=
      sum_nonneg fun s _ ↦ term_nn _ (rad_pos (he.trans hr) s)
    rw [objectiveCalls, Nat.cast_one]
    unfold factor
    linarith only [hs, ho, div_nonneg P.data.var he.le]
  | some i =>
    change F i = P at hk
    subst P
    exact objective_count (pars F) (opLip F) (fun i ↦ (F i).hm) he hr i hm

set_option maxHeartbeats 800000 in
theorem separate_cost (L : Layout G w f g) (he : 0 < ε) (hr : ε < R) :
    let S := stages R ε
    (fCost L R ε : ℝ) ≤ 64 * factor * (S + order p R S + p.V / ε) ∧
    (gCost L R ε : ℝ) ≤ 64 * factor * (S + order q R S + q.V / ε) ∧
    (jointCost L R ε : ℝ) ≤ 128 * factor * ((1 + max M N + c) * S) := by
  have hx := kept_cost (P := left Y f) (j := L.x) (F := L.parts) he hr L.fst rfl
  have hy := kept_cost (P := right X g) (j := L.y) (F := L.parts) he hr L.snd rfl
  refine ⟨hx, hy, ?_⟩
  have hdata : pars L.parts L.g = unitData := L.gData
  have hM : opLip L.parts L.g = max M N + c := L.gM
  have h := operator_count (pars L.parts) (opLip L.parts)
    (fun i ↦ (L.parts i).hm) he hr L.g (by rw [hdata]; rfl)
    (by rw [hdata]; rfl) (by rw [hdata]; rfl)
  rw [hM, ← add_assoc] at h
  rw [jointCost, Nat.cast_mul, Nat.cast_ofNat]
  exact h

end Saddle.Stochastic.Sliding
