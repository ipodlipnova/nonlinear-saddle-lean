import Saddle.TwoTerms

/-! Convex-concave couplings. Both partials are obtained with a single charged call.
The second component is the gradient of the negative section. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets
open scoped RealInnerProductSpace

variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {K D R : Bill} {P Q M N c : ℝ}

abbrev pair (x : X) (y : Y) : Pair X Y := WithLp.toLp 2 (x,y)

structure Link (O : System Ω U) (X Y : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (M N c : ℝ) (R : Bill) where
  left : Y → Term O X M R
  right : X → Term O Y N R
  matchVal : ∀ w x y, ((left y).fn w).val x + ((right x).fn w).val y = 0
  pos : 0 ≤ c
  crossX : ∀ w x y v,
    ‖((left y).fn w).grad x - ((left v).fn w).grad x‖ ≤ c * ‖y-v‖
  crossY : ∀ w x u y,
    ‖((right x).fn w).grad y - ((right u).fn w).grad y‖ ≤ c * ‖x-u‖
  read : ∀ x y, Read O R (fun w ↦ pair (((left y).fn w).grad x) (((right x).fn w).grad y))

namespace Link

variable (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D)

abbrev dx (w : Ω) (x : X) (y : Y) := ((G.left y).fn w).grad x
abbrev dy (w : Ω) (x : X) (y : Y) := ((G.right x).fn w).grad y
abbrev val (w : Ω) (x : X) (y : Y) := ((G.left y).fn w).val x

def field (w : Ω) (z : Pair X Y) : Pair X Y :=
  pair (z.fst + G.dx w z.fst z.snd + (p.fn w).grad z.fst)
    (z.snd + G.dy w z.fst z.snd + (q.fn w).grad z.snd)

theorem read_field (z : Pair X Y) : Read O (K+D+R) fun w ↦ G.field p q w z :=
  ((p.read z.fst).combine (q.read z.snd) pair).combine (G.read z.fst z.snd)
    fun a g ↦ pair (z.fst + g.fst + a.fst) (z.snd + g.snd + a.snd)

theorem concave (w : Ω) (x : X) (y v : Y) :
    G.val w x v ≤ G.val w x y + ⟪-G.dy w x y, v-y⟫ := by
  rw [inner_neg_left]
  unfold val dy
  linarith only [G.matchVal w x y, G.matchVal w x v, ((G.right x).fn w).lower y v]

def problem (w : Ω) (r : Pair X Y) (hr : G.field p q w r = 0) : Problem X Y :=
  Problem.ofCoupling (p.fn w) (q.fn w) (G.val w) (G.dx w) (fun x y ↦ -G.dy w x y)
    r.fst r.snd (fun x y a ↦ ((G.left y).fn w).lower x a) (G.concave w)
    (eq_neg_of_add_eq_zero_left (congrArg (fun z : Pair X Y ↦ z.fst) hr))
    (by rw [sub_neg_eq_add]
        exact eq_neg_of_add_eq_zero_left (congrArg (fun z : Pair X Y ↦ z.snd) hr))

theorem problem_field (w : Ω) (r : Pair X Y) (hr : G.field p q w r = 0) (z : Pair X Y) :
    (G.problem p q w r hr).field z = G.field p q w z := by
  change pair _ (z.snd - -G.dy w z.fst z.snd + _) = _
  rw [sub_neg_eq_add]
  rfl

theorem unit (hc : c ≤ 1) (w : Ω) (r : Pair X Y) (hr : G.field p q w r = 0) :
    UnitCross (G.problem p q w r hr) := by
  constructor
  · intro x y v
    change ‖x + G.dx w x y - (x + G.dx w x v)‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    exact (G.crossX w x y v).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  · intro x u y
    change ‖y - -G.dy w x y - (y - -G.dy w u y)‖ ≤ _
    rw [sub_neg_eq_add, sub_neg_eq_add, add_sub_add_left_eq_sub]
    exact (G.crossY w x u y).trans (mul_le_of_le_one_left (norm_nonneg _) hc)

def swap : Link O Y X N M c R where
  left := G.right
  right := G.left
  matchVal w y x := by rw [add_comm]; exact G.matchVal w x y
  pos := G.pos
  crossX w y x u := G.crossY w x u y
  crossY w y v x := G.crossX w x y v
  read y x := (G.read x y).map fun z ↦ pair z.snd z.fst

def divide (m : ℝ) (hm : 0 < m) : Link O X Y (M/m) (N/m) (c/m) R where
  left y := (G.left y).divide m hm 0
  right x := (G.right x).divide m hm 0
  matchVal w x y := by
    simp [Term.divide, ← add_div, G.matchVal]
  pos := div_nonneg G.pos hm.le
  crossX w x y v := by
    simp only [Term.divide, add_zero, ← smul_sub, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hm.le)]
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.crossX w x y v) (by positivity)
  crossY w x u y := by
    simp only [Term.divide, add_zero, ← smul_sub, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hm.le)]
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.crossY w x u y) (by positivity)
  read x y := (G.read x y).map (fun z ↦ pair (m⁻¹ • z.fst + 0) (m⁻¹ • z.snd + 0))

def zero (O : System Ω U) (X Y : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] : Link O X Y 0 0 0 0 where
  left _ := Term.zero O X
  right _ := Term.zero O Y
  matchVal _ _ _ := zero_add _
  pos := le_rfl
  crossX _ _ _ _ := by simp [Term.zero, zeroSmooth]
  crossY _ _ _ _ := by simp [Term.zero, zeroSmooth]
  read _ _ := Read.const O (pair 0 0)

end Link

def budget (H P Q W : ℝ) (K D R : Bill) :=
  scale (H * weight P) K + scale (H * weight Q) D + scale (H*W) R

end Saddle.Oracle
