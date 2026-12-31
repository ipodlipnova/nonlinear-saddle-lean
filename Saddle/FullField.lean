import Saddle.Separation
import Saddle.Comparison

/-! The full-function oracle, with both partial gradients charged as a single call. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Saddle.Normalization Real Set
open scoped RealInnerProductSpace
variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Every ask node costs one. The label is ignored. -/
def Plan.total {V : Type} (h : U → U) : Plan U V → ℕ
  | .done _ => 0
  | .ask _ z next => 1 + Plan.total h (next (h z))

theorem Plan.total_eq {V : Type} (h : U → U) (p : Plan U V) :
    p.total h = ∑ i, p.count (fun _ ↦ h) i := by
  induction p with
  | done => simp [total, count]
  | ask i z next ih => simp [total, count, Finset.sum_add_distrib, ih]

structure Shape where
  μx : ℝ
  μy : ℝ
  Lx : ℝ
  Ly : ℝ
  Lxy : ℝ
  hx : 0 < μx
  hy : 0 < μy
  hLx : μx ≤ Lx
  hLy : μy ≤ Ly
  hxy : 0 ≤ Lxy

def Shape.params (B : Shape) : Params :=
  ⟨B.μx,B.μy,B.μx,B.μy,B.Lx-B.μx,B.Ly-B.μy,B.Lxy,B.hx,B.hy,
    le_rfl,le_rfl, sub_nonneg.mpr B.hLx,sub_nonneg.mpr B.hLy,B.hxy⟩

structure Full (X Y : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (B : Shape) where
  F : X → Y → ℝ
  gx : X → Y → X
  gy : X → Y → Y
  grad_x : ∀ y x, HasGradientAt (fun u ↦ F u y) (gx x y) x
  grad_y : ∀ x y, HasGradientAt (fun v ↦ -F x v) (gy x y) y
  sc_x : ∀ y, StrongConvexOn univ B.μx (fun u ↦ F u y)
  sc_y : ∀ x, StrongConvexOn univ B.μy (fun v ↦ -F x v)
  lip_x : ∀ x y u v, ‖gx x y - gx u v‖ ≤ B.Lx*‖x-u‖ + B.Lxy*‖y-v‖
  lip_y : ∀ x y u v, ‖gy x y - gy u v‖ ≤ B.Lxy*‖x-u‖ + B.Ly*‖y-v‖

def Term.offset {O : System Ω U} {P : ℝ} {K : Bill} (p : Term O X P K) (l : ℝ) :
    Term O X P K where
  fn w := {
    val := fun x ↦ (p.fn w).val x + l
    grad := (p.fn w).grad
    L := P
    lower := by intro x y; linarith only [(p.fn w).lower x y]
    upper := by
      intro x y
      have h := (p.fn w).upper x y
      rw [p.level] at h
      linarith only [h] }
  level _ := rfl
  pos := p.pos
  fee := p.fee
  read := p.read

namespace Full
variable {B : Shape} (w : Full X Y B)

def reply (z : Pair X Y) := pair (w.gx z.fst z.snd) (w.gy z.fst z.snd)

def oracle (B : Shape) : System (Full X Y B) (Pair X Y) := fun v _ ↦ v.reply

theorem modelX (y : Y) : Models (fun x ↦ w.F x y) (fun x ↦ w.gx x y) B.μx B.Lx :=
  first_order (w.grad_x y) (w.sc_x y) (fun x u ↦ by simpa using w.lip_x x y u y)

theorem modelY (x : X) : Models (fun y ↦ -w.F x y) (w.gy x) B.μy B.Ly :=
  first_order (w.grad_y x) (w.sc_y x) (fun y v ↦ by simpa using w.lip_y x y x v)

def link (B : Shape) : Link (oracle (X := X) (Y := Y) B) X Y (B.Lx/B.μx-1)
    (B.Ly/B.μy-1) (B.Lxy/√(B.μx*B.μy)) (price 2) where
  left y := (reduced B.hx B.hLx
    (fun w x ↦ w.F x (unscale B.μy y)) (fun w x ↦ w.gx x (unscale B.μy y))
    (fun w ↦ w.modelX _) (price_pos 2)
    (fun x ↦ (Read.query (oracle B) 2 (pair x (unscale B.μy y))).map WithLp.fst)).offset (‖y‖^2/2)
  right x := (reduced B.hy B.hLy
    (fun w y ↦ -w.F (unscale B.μx x) y) (fun w y ↦ w.gy (unscale B.μx x) y)
    (fun w ↦ w.modelY _) (price_pos 2)
    (fun y ↦ (Read.query (oracle B) 2 (pair (unscale B.μx x) y)).map WithLp.snd)).offset (‖x‖^2/2)
  matchVal w x y := by
    simp only [Term.offset, reduced, smoothOf, remainder]
    ring
  pos := div_nonneg B.hxy (sqrt_nonneg _)
  crossX w x y v := by
    have h := scaled_bound B.hx B.hy w.lip_x x x y v
    rw [sub_self,norm_zero,mul_zero,zero_add] at h
    change ‖scaledPartial w.gx B.μx B.μy x y - x - (scaledPartial w.gx B.μx B.μy x v - x)‖ ≤ _
    rw [sub_sub_sub_cancel_right]
    exact h
  crossY w x u y := by
    have h := scaled_bound (gx := fun y x ↦ w.gy x y) (D := B.Ly) (F := B.Lxy)
      B.hy B.hx (fun y x v u ↦ by rw [add_comm]; exact w.lip_y x y u v) y y x u
    rw [sub_self,norm_zero,mul_zero,zero_add,mul_comm B.μy B.μx] at h
    let j := fun y x ↦ w.gy x y
    change ‖scaledPartial j B.μy B.μx y x - y - (scaledPartial j B.μy B.μx y u - y)‖ ≤ _
    rw [sub_sub_sub_cancel_right]
    exact h
  read x y := (Read.query (oracle B) 2 (pair (unscale B.μx x) (unscale B.μy y))).map
    (fun z ↦ pair ((1/√B.μx) • z.fst - x) ((1/√B.μy) • z.snd - y))

abbrev normalized (B : Shape) (w : Full X Y B) :=
  (link B).field (Term.zero (oracle B) X) (Term.zero (oracle B) Y) w

theorem strict (r : Pair X Y) (hr : normalized B w r = 0) :
    StrictAt B.params w.F (fromScaled B.params r) := by
  let z := fromScaled B.params r
  have hx := congrArg (fun v : Pair X Y ↦ v.fst) hr
  have hy := congrArg (fun v : Pair X Y ↦ v.snd) hr
  change r.fst + ((1/√B.μx) • w.gx z.fst z.snd - r.fst) + 0 = 0 at hx
  change r.snd + ((1/√B.μy) • w.gy z.fst z.snd - r.snd) + 0 = 0 at hy
  rw [add_zero, add_sub_cancel] at hx hy
  have x0 := (smul_eq_zero.mp hx).resolve_left (by have := B.hx; positivity)
  have y0 := (smul_eq_zero.mp hy).resolve_left (by have := B.hy; positivity)
  intro x y
  have h1 := (w.modelX z.snd z.fst x).1
  have h2 := (w.modelY z.fst z.snd y).1
  simp only [x0, y0, inner_zero_left, add_zero] at h1 h2
  refine ⟨?_,h1⟩
  change w.F z.fst y + B.μy/2*‖y-z.snd‖^2 ≤ w.F z.fst z.snd
  linarith only [h2]

end Full
end Saddle.Oracle
