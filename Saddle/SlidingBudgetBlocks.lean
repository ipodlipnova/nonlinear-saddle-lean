import Saddle.StochasticStage
import Saddle.SlideModelList
import Saddle.SlidingBudgetCost

/-! # The three components of the normalized saddle problem for sliding -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Budgets Saddle.Holder
open scoped RealInnerProductSpace
variable {W U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System W U} {M N c : ℝ} {D : Bill}
variable {p q : TermData}

def left (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (f : Remainder X p) : Component (Energy.Pair X Y) where
  f z := f.val z.fst
  g z := pair (f.grad z.fst) 0
  Q _ := 0
  data := p
  M := 0
  hm := le_rfl
  model := by
    refine ⟨?_, ?_, p.vn, p.vu, p.hn⟩
    · intro z u
      change f.val z.fst + (⟪f.grad z.fst, u.fst - z.fst⟫ + ⟪(0 : Y), u.snd - z.snd⟫)
        ≤ f.val u.fst
      rw [inner_zero_left, add_zero]
      exact f.data.lower _ _
    intro z u _
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖f.grad z.fst - f.grad u.fst‖ ^ 2 + ‖(0:Y) - 0‖ ^ 2) ≤ _
    rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sqrt_sq (norm_nonneg _)]
    exact (f.data.all_bound _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (WithLp.norm_fst_le X (z-u)) p.vn) p.hn)
  monotone := by simp
  lip := by simp

def right (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (g : Remainder Y q) : Component (Energy.Pair X Y) where
  f z := g.val z.snd
  g z := pair 0 (g.grad z.snd)
  Q _ := 0
  data := q
  M := 0
  hm := le_rfl
  model := by
    refine ⟨?_, ?_, q.vn, q.vu, q.hn⟩
    · intro z u
      change g.val z.snd + (⟪(0 : X), u.fst - z.fst⟫ + ⟪g.grad z.snd, u.snd - z.snd⟫)
        ≤ g.val u.snd
      rw [inner_zero_left, zero_add]
      exact g.data.lower _ _
    intro z u _
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0:X) - 0‖ ^ 2 + ‖g.grad z.snd - g.grad u.snd‖ ^ 2) ≤ _
    rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      Real.sqrt_sq (norm_nonneg _)]
    exact (g.data.all_bound _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (WithLp.norm_snd_le X (z-u)) q.vn) q.hn)
  monotone := by simp
  lip := by simp

def unitData : TermData := ⟨1, 1, 0, zero_le_one, le_rfl, zero_le_one, le_rfl⟩

/-- The special component uses the known unit quadratic and the exact joint oracle. -/
def joint (G : Link O X Y M N c D) (w : W) : Component (Energy.Pair X Y) where
  f z := ‖z‖ ^ 2 / 2
  g z := z
  Q := phi G w
  data := unitData
  M := max M N + c
  hm := add_nonneg (le_max_of_le_left (G.left 0).pos) G.pos
  model := by
    refine ⟨?_, ?_, zero_le_one, le_rfl, zero_le_one⟩
    · intro x y
      exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg ‖y - x‖) zero_le_two)).trans_eq
        (quadratic_identity y x).symm
    intro x y _
    change ‖x - y‖ ≤ 1 * ‖x - y‖ ^ (1 : ℝ)
    rw [Real.rpow_one, one_mul]
  monotone := phi_mono G w
  lip := phi_lip G w

theorem joint_active (G : Link O X Y M N c D) (w : W) : (joint G w).Active := by
  have := (joint G w).hm
  change 0 < 1 + (joint G w).M + 0
  linarith

/-- An inactive pair has a constant gradient and zero variance. -/
theorem inactive (P : Component X) (h : ¬P.Active) :
    P.data.H = 0 ∧ P.M = 0 ∧ P.data.V = 0 := by
  have h0 := le_of_not_gt h
  have h1 := P.data.hn
  have h2 := P.hm
  have h3 := P.data.var
  exact ⟨by linarith, by linarith, by linarith⟩

theorem inactive_model (P : Component X) (h : ¬P.Active) :
    Holder.Data P.f P.g P.data.v 0 := (inactive P h).1 ▸ P.model

/-- Single deterministic gradient query at zero suffices to add an inactive affine
remainder to another function. Its additive constant cancels from the gap. -/
def absorb (P T : Component X) (h : ¬P.Active) : Component X where
  f z := T.f z + P.f z
  g z := T.g z + P.g 0
  Q := T.Q
  data := T.data
  M := T.M
  hm := T.hm
  model := by
    refine ⟨?_, ?_, T.data.vn, T.data.vu, T.data.hn⟩
    · intro x y
      rw [inner_add_left, (inactive_model P h).constant 0 x]
      linarith only [T.model.lower x y, P.model.lower x y]
    intro x y _
    rw [add_sub_add_right_eq_sub]
    exact T.model.all_bound x y
  monotone := T.monotone
  lip := T.lip

end Saddle.Stochastic.Sliding
