import Saddle.HolderSaddle
import Saddle.HolderModel
import Saddle.NoisyEnergy
import Saddle.Restart

/-!
# Instantiating the inexact outer step at a true saddle

The problem data vary with the stage radius, but the solution certificate
and the selected subgradients are unchanged.
-/
noncomputable section
namespace Saddle.Holder
open Saddle.Energy Saddle.Oracle Saddle.Budgets Saddle.Stochastic
open scoped RealInnerProductSpace

variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {M N c : ℝ} {R : Bill}
variable {p : X → ℝ} {q : Y → ℝ} {a : X → X} {b : Y → Y}
variable {G : Link O X Y M N c R} {w : Ω}
variable {z : Pair X Y} {r n v H : ℝ}

def Data.stageModel (d : Data p a v H) (hr : 0 < r) (hn : 0 < n)
    (hs : size v H r ≤ n) : Noisy.Model X where
  val := p
  grad := a
  L := n ^ 2
  δ := r / (400 * n)
  lower := d.lower
  upper := d.stage hr hn hs

def Solution.problem (h : Solution G w p q z) (P Q : TermData)
    (hp : Data p a P.v P.H) (hq : Data q b Q.v Q.H) (hr : 0 < r) :
    Noisy.Problem X Y where
  p := hp.stageModel hr (zero_lt_one.trans_le (nScale_one P Q r))
    ((le_max_left _ _).trans (le_max_right _ _))
  q := hq.stageModel hr (zero_lt_one.trans_le (nScale_one P Q r))
    ((le_max_right _ _).trans (le_max_right _ _))
  H x y := ‖y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - G.val w x y
  w x y := x + G.dx w x y
  e x y := y + G.dy w x y
  xs := z.fst
  ys := z.snd
  upperX x y u := by
    have hc : G.val w x y + ⟪G.dx w x y, u - x⟫ ≤ G.val w u y :=
      ((G.left y).fn w).lower x u
    rw [inner_add_left]
    linarith only [hc, quadratic_identity u x]
  lowerY x y t := by
    have hc := G.concave w x y t
    rw [inner_neg_left] at hc
    rw [inner_add_left]
    linarith only [hc, quadratic_identity t y]
  statX := h.statX
  statY := h.statY

theorem Solution.problem_parameters (h : Solution G w p q z) (P Q : TermData)
    (hp : Data p a P.v P.H) (hq : Data q b Q.v Q.H) (hr : 0 < r) :
    let F := h.problem P Q hp hq hr
    let B := 64 * nScale P Q r ^ 2
    F.p.L ≤ B / 64 ∧ F.q.L ≤ B / 64 ∧
      (∀ x y, F.w x y = x + G.dx w x y) ∧ (∀ x y, F.e x y = y + G.dy w x y) := by
  intro F B
  have he : nScale P Q r ^ 2 ≤ B / 64 := by unfold B; linarith
  exact ⟨he, he, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end Saddle.Holder
