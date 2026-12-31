import Saddle.Recursive

/-! Composition with affine maps and the oracle for the diagonal change of metric. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets
open scoped RealInnerProductSpace
variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {K D R : Bill} {P Q M N c : ℝ}

def gate {T : Type} [Zero T] (e : Bool) (x : T) : T := if e then x else 0

theorem gate_valid (e : Bool) (P : ℝ) (K : Bill) : Valid e (gate e P) (gate e K) := by
  intro h; simp [gate,h]

namespace Term
variable (p : Term O X P K)

def pull (k : ℝ) (b : X) (offset : ℝ) : Term O X (k^2*P) K where
  fn w := {
    val := fun x ↦ (p.fn w).val (b + k • x) + offset
    grad := fun x ↦ k • (p.fn w).grad (b + k • x)
    L := k^2*P
    lower := by
      intro x y
      have h := (p.fn w).lower (b + k • x) (b + k • y)
      rw [add_sub_add_left_eq_sub, ← smul_sub, real_inner_smul_right] at h
      rw [real_inner_smul_left]
      linarith only [h]
    upper := by
      intro x y
      have h := (p.fn w).upper (b + k • x) (b + k • y)
      rw [add_sub_add_left_eq_sub, ← smul_sub, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, p.level] at h
      rw [real_inner_smul_left]
      linarith only [h] }
  level _ := rfl
  pos := mul_nonneg (sq_nonneg _) p.pos
  fee := p.fee
  read x := (p.read (b+k • x)).map (k • ·)

def keep (e : Bool) : Term O X (gate e P) (gate e K) where
  fn w := if e then p.fn w else zeroSmooth X
  level w := by cases e <;> simp [gate,zeroSmooth,p.level]
  pos := by cases e <;> simp [gate,p.pos]
  fee := by cases e <;> simp [gate,p.fee]
  read x := by
    cases e
    · exact Read.const O 0
    · exact p.read x

theorem keep_grad (e : Bool) (k : ℝ) (b : X) (w : Ω) (z : X) :
    (((p.pull k b 0).keep e).fn w).grad z =
    k • gate e ((p.fn w).grad (b + k • z)) := by
  cases e <;> simp [gate,keep,pull,zeroSmooth]

theorem fetch (e : Bool) (x : X) :
    Read O (gate e K) fun w ↦ gate e ((p.fn w).grad x) := by
  cases e
  · exact Read.const O 0
  · exact p.read x

end Term

namespace Link
variable (G : Link O X Y M N c R)

def pull (k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    Link O X Y (k^2*(1+M)) (l^2*(1+N)) (k*l*c) R where
  left y := (G.left (l • y)).ridge.pull k 0 (-(‖l • y‖^2 / 2))
  right x := (G.right (k • x)).ridge.pull l 0 (-(‖k • x‖^2 / 2))
  matchVal w x y := by
    simp only [Term.pull, Term.ridge, zero_add]
    linarith only [G.matchVal w (k • x) (l • y)]
  pos := mul_nonneg (mul_nonneg hk hl) G.pos
  crossX w x y v := by
    simp only [Term.pull, Term.ridge, zero_add, ← smul_sub, add_sub_add_left_eq_sub,
      norm_smul, Real.norm_of_nonneg hk]
    have h := G.crossX w (k • x) (l • y) (l • v)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl] at h
    linarith only [mul_le_mul_of_nonneg_left h hk]
  crossY w x u y := by
    simp only [Term.pull, Term.ridge, zero_add, ← smul_sub, add_sub_add_left_eq_sub,
      norm_smul, Real.norm_of_nonneg hl]
    have h := G.crossY w (k • x) (k • u) (l • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hk] at h
    linarith only [mul_le_mul_of_nonneg_left h hl]
  read x y := by
    simp only [Term.pull, Term.ridge, zero_add]
    exact (G.read (k • x) (l • y)).map fun z ↦ pair
      (k • (k • x + z.fst)) (l • (l • y + z.snd))

theorem pull_dx (k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) (w : Ω) (x : X) (y : Y) :
    (G.pull k l hk hl).dx w x y = k • (k • x + G.dx w (k • x) (l • y)) := by
  simp [pull, dx, Term.pull, Term.ridge]

theorem pull_dy (k l : ℝ) (hk : 0 ≤ k) (hl : 0 ≤ l) (w : Ω) (x : X) (y : Y) :
    (G.pull k l hk hl).dy w x y = l • (l • y + G.dy w (k • x) (l • y)) := by
  simp [pull, dy, Term.pull, Term.ridge]

end Link
end Saddle.Oracle
