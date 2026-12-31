import Saddle.HolderInclusion
import Saddle.SaddlePoint

/-!
# The nonsmooth saddle is well defined

We instantiate the subgradient inclusion with the exact two-block coupling of
the deterministic formalization. No equality between the optimal subgradient and
the oracle selection is needed.
-/
noncomputable section
namespace Saddle.Holder
open Saddle.Energy Saddle.Oracle Saddle.Budgets
open scoped RealInnerProductSpace

variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {M N c : ℝ} {R : Bill}
variable {p : X → ℝ} {q : Y → ℝ} {a : X → X} {b : Y → Y}
variable {G : Link O X Y M N c R} {w : Ω}

/-- Coupling gradient with the sign convention of the saddle operator. -/
def phi (G : Link O X Y M N c R) (w : Ω) (z : Pair X Y) :=
  pair (G.dx w z.fst z.snd) (G.dy w z.fst z.snd)

def remainderSum (p : X → ℝ) (q : Y → ℝ) (z : Pair X Y) := p z.fst + q z.snd

def objective (G : Link O X Y M N c R) (w : Ω) (p : X → ℝ) (q : Y → ℝ)
    (x : X) (y : Y) := ‖x‖ ^ 2 / 2 + p x + G.val w x y - (‖y‖ ^ 2 / 2 + q y)

/-- Root of the inclusion in normalized coordinates. -/
def Solution (G : Link O X Y M N c R) (w : Ω) (p : X → ℝ) (q : Y → ℝ)
    (z : Pair X Y) := Supports (remainderSum p q) z (-(z + phi G w z))

theorem phi_mono (G : Link O X Y M N c R) (w : Ω) (u v : Pair X Y) :
    0 ≤ ⟪phi G w u - phi G w v, u - v⟫ :=
  G.mono (Term.zero O X) (Term.zero O Y) w 2 u v

theorem phi_lip (G : Link O X Y M N c R) (w : Ω) (u v : Pair X Y) :
    ‖phi G w u - phi G w v‖ ≤ (max M N + c) * ‖u - v‖ :=
  G.lip (Term.zero O X) (Term.zero O Y) w 2 u v

theorem sum_supports (ha : ∀ x, Supports p x (a x))
    (hb : ∀ y, Supports q y (b y)) (z : Pair X Y) :
    Supports (remainderSum p q) z (pair (a z.fst) (b z.snd)) := by
  intro u
  change p z.fst + q z.snd + (⟪a z.fst, u.fst - z.fst⟫ + ⟪b z.snd, u.snd - z.snd⟫) ≤
    p u.fst + q u.snd
  linarith only [ha z.fst u.fst, hb z.snd u.snd]

theorem solution_exists [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (G : Link O X Y M N c R) (w : Ω)
    (ha : ∀ x, Supports p x (a x)) (hb : ∀ y, Supports q y (b y)) :
    ∃! z, Solution G w p q z := by
  have hL : 0 ≤ max M N + c := add_nonneg (le_max_of_le_left (G.left 0).pos) G.pos
  exact inclusion (sum_supports ha hb) hL (phi_mono G w) (phi_lip G w)

variable {z : Pair X Y}

theorem Solution.statX (h : Solution G w p q z) (x : X) :
    p z.fst - ⟪z.fst + G.dx w z.fst z.snd, x - z.fst⟫ ≤ p x := by
  have e := h (pair x z.snd)
  rw [inner_neg_left] at e
  change p z.fst + q z.snd + -(⟪z.fst + G.dx w z.fst z.snd, x - z.fst⟫ +
    ⟪z.snd + G.dy w z.fst z.snd, z.snd - z.snd⟫) ≤ p x + q z.snd at e
  rw [sub_self, inner_zero_right] at e
  linarith only [e]

theorem Solution.statY (h : Solution G w p q z) (y : Y) :
    q z.snd - ⟪z.snd + G.dy w z.fst z.snd, y - z.snd⟫ ≤ q y := by
  have e := h (pair z.fst y)
  rw [inner_neg_left] at e
  change p z.fst + q z.snd + -(⟪z.fst + G.dx w z.fst z.snd, z.fst - z.fst⟫ +
    ⟪z.snd + G.dy w z.fst z.snd, y - z.snd⟫) ≤ p z.fst + q y at e
  rw [sub_self, inner_zero_right] at e
  linarith only [e]

theorem Solution.comparator (h : Solution G w p q z) (u : Pair X Y) :
    ‖u - z‖ ^ 2 / 2 ≤ (remainderSum p q u + ‖u‖ ^ 2 / 2) -
      (remainderSum p q z + ‖z‖ ^ 2 / 2) + ⟪phi G w z, u - z⟫ :=
  fixed_comparator h u

theorem quadratic_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ‖u‖ ^ 2 / 2 = ‖v‖ ^ 2 / 2 + ⟪v, u - v⟫ + ‖u - v‖ ^ 2 / 2 := by
  rw [norm_sub_rev u v, norm_sub_sq_real v u, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

theorem Solution.strict (h : Solution G w p q z) (x : X) (y : Y) :
    objective G w p q z.fst y + ‖y - z.snd‖ ^ 2 / 2 ≤ objective G w p q z.fst z.snd ∧
    objective G w p q z.fst z.snd + ‖x - z.fst‖ ^ 2 / 2 ≤ objective G w p q x z.snd := by
  have hx := h.statX x
  have hy := h.statY y
  rw [inner_add_left] at hx hy
  have hc := G.concave w z.fst z.snd y
  rw [inner_neg_left] at hc
  have hd : G.val w z.fst z.snd + ⟪G.dx w z.fst z.snd, x - z.fst⟫ ≤
      G.val w x z.snd := ((G.left z.snd).fn w).lower z.fst x
  unfold objective
  constructor
  · linarith only [hy, hc, quadratic_identity y z.snd]
  · linarith only [hx, hd, quadratic_identity x z.fst]

theorem Solution.saddle (h : Solution G w p q z) :
    SaddleAt (objective G w p q) z := by
  intro x y
  obtain ⟨hl, hu⟩ := h.strict x y
  constructor
  · linarith only [hl, sq_nonneg ‖y - z.snd‖]
  · linarith only [hu, sq_nonneg ‖x - z.fst‖]

theorem Solution.unique (h : Solution G w p q z) {u : Pair X Y}
    (hu : SaddleAt (objective G w p q) u) : u = z := by
  obtain ⟨hl, hr⟩ := h.strict u.fst u.snd
  obtain ⟨ha, hb⟩ := hu z.fst z.snd
  have hzero : ‖u.fst - z.fst‖ ^ 2 + ‖u.snd - z.snd‖ ^ 2 = 0 := by
    linarith only [hl, hr, ha, hb, sq_nonneg ‖u.fst - z.fst‖, sq_nonneg ‖u.snd - z.snd‖]
  have hnorm : ‖u - z‖ = 0 := by
    rw [WithLp.prod_norm_eq_of_L2]
    exact (congrArg Real.sqrt hzero).trans Real.sqrt_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Existence and uniqueness of a global saddle for nonsmooth composite terms. -/
theorem saddle_exists [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (G : Link O X Y M N c R) (w : Ω)
    (ha : ∀ x, Supports p x (a x)) (hb : ∀ y, Supports q y (b y)) :
    ∃! z, SaddleAt (objective G w p q) z := by
  obtain ⟨z, hz, _⟩ := solution_exists G w ha hb
  exact ⟨z, hz.saddle, fun _ h ↦ hz.unique h⟩

end Saddle.Holder
