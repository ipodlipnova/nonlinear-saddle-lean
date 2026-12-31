import Saddle.FirstOrder

/-! The three-oracle model in the original coordinates of Assumption 2.1. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Saddle.Normalization Real Set
open scoped RealInnerProductSpace
variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

structure Params where
  μx : ℝ
  μy : ℝ
  Lf : ℝ
  Lg : ℝ
  Lxx : ℝ
  Lyy : ℝ
  Lxy : ℝ
  hx : 0 < μx
  hy : 0 < μy
  hf : μx ≤ Lf
  hg : μy ≤ Lg
  hxx : 0 ≤ Lxx
  hyy : 0 ≤ Lyy
  hxy : 0 ≤ Lxy

/-- gy is the gradient of the negative y-section. The value functions occur
in the hypotheses and in the specification, never in the answer of the oracle. -/
structure Instance (X Y : Type)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (A : Params) where
  f : X → ℝ
  g : Y → ℝ
  G : X → Y → ℝ
  df : X → X
  dg : Y → Y
  gx : X → Y → X
  gy : X → Y → Y
  grad_f : ∀ x, HasGradientAt f (df x) x
  grad_g : ∀ y, HasGradientAt g (dg y) y
  grad_x : ∀ y x, HasGradientAt (fun u ↦ G u y) (gx x y) x
  grad_y : ∀ x y, HasGradientAt (fun v ↦ -G x v) (gy x y) y
  sc_f : StrongConvexOn univ A.μx f
  sc_g : StrongConvexOn univ A.μy g
  cv_x : ∀ y, ConvexOn ℝ univ (fun u ↦ G u y)
  cv_y : ∀ x, ConvexOn ℝ univ (fun v ↦ -G x v)
  lip_f : ∀ x u, ‖df x - df u‖ ≤ A.Lf * ‖x-u‖
  lip_g : ∀ y v, ‖dg y - dg v‖ ≤ A.Lg * ‖y-v‖
  lip_x : ∀ x y u v, ‖gx x y - gx u v‖ ≤ A.Lxx*‖x-u‖ + A.Lxy*‖y-v‖
  lip_y : ∀ x y u v, ‖gy x y - gy u v‖ ≤ A.Lxy*‖x-u‖ + A.Lyy*‖y-v‖

theorem price_pos (i : Id) : 0 ≤ price i := by
  intro a; by_cases h : a = i <;> simp [price,h]

omit [CompleteSpace X] in
theorem scaled_models {f : X → ℝ} {g : X → X} {μ L : ℝ} (hμ : 0 < μ)
    (h : Models f g 0 L) :
    Models (fun x ↦ f (unscale μ x)) (fun x ↦ (1/√μ) • g (unscale μ x)) 0 (L/μ) := by
  intro x y
  have he : ⟪g (unscale μ x), unscale μ y - unscale μ x⟫ =
      1/√μ*⟪g (unscale μ x), y-x⟫ := by
    unfold unscale; rw [← smul_sub,real_inner_smul_right]
  obtain ⟨hl,hu⟩ := h (unscale μ x) (unscale μ y)
  rw [he] at hl
  rw [he,unscale_dist,mul_pow,div_pow,one_pow,sq_sqrt hμ.le] at hu
  rw [real_inner_smul_left]
  rw [show L / 2 * (1 / μ * ‖y-x‖^2) = L / μ / 2 * ‖y-x‖^2 by ring] at hu
  exact ⟨by simpa using hl,hu⟩

def smoothOf {L : ℝ} (f : X → ℝ) (g : X → X) (h : Models f g 0 L) : Smooth X where
  val := f
  grad := g
  L := L
  lower x y := by simpa using (h x y).1
  upper x y := (h x y).2

def reduced {μ L : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (f : Ω → X → ℝ) (g : Ω → X → X)
    (h : ∀ w, Models (f w) (g w) μ L) {O : System Ω U} {K : Bill} (hk : 0 ≤ K)
    (read : ∀ x, Read O K (fun w ↦ g w x)) : Term O X (L/μ-1) K where
  fn w := smoothOf _ _ (remainder_models hμ (h w))
  level _ := rfl
  pos := sub_nonneg.mpr ((one_le_div hμ).mpr hL)
  fee := hk
  read x := (read (unscale μ x)).map fun v ↦ (1/√μ) • v - x

namespace Instance

variable (A : Params)
def oracle : System (Instance X Y A) (Pair X Y) :=
  fun w ↦ ![fun z ↦ pair (w.df z.fst) 0, fun z ↦ pair 0 (w.dg z.snd),
    fun z ↦ pair (w.gx z.fst z.snd) (w.gy z.fst z.snd)]

abbrev raw (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (A : Params) :=
  oracle (X := X) (Y := Y) A

def p : Term (raw X Y A) X (A.Lf/A.μx-1) (price 0) :=
  reduced A.hx A.hf f df (fun w ↦ first_order w.grad_f w.sc_f w.lip_f) (price_pos 0)
    (fun x ↦ (Read.query (raw X Y A) 0 (pair x 0)).map WithLp.fst)

def q : Term (raw X Y A) Y (A.Lg/A.μy-1) (price 1) :=
  reduced A.hy A.hg g dg (fun w ↦ first_order w.grad_g w.sc_g w.lip_g) (price_pos 1)
    (fun y ↦ (Read.query (raw X Y A) 1 (pair 0 y)).map WithLp.snd)

variable {A} (w : Instance X Y A)

theorem modelX (y : Y) : Models (fun u ↦ w.G u y) (fun u ↦ w.gx u y) 0 A.Lxx :=
  first_order (w.grad_x y) (strongConvexOn_zero.mpr (w.cv_x y))
    (fun x u ↦ by simpa using w.lip_x x y u y)

theorem modelY (x : X) : Models (fun v ↦ -w.G x v) (w.gy x) 0 A.Lyy :=
  first_order (w.grad_y x) (strongConvexOn_zero.mpr (w.cv_y x))
    (fun y v ↦ by simpa using w.lip_y x y x v)

variable (A)
def link : Link (raw X Y A) X Y (A.Lxx/A.μx) (A.Lyy/A.μy)
    (A.Lxy/√(A.μx*A.μy)) (price 2) where
  left y := {
    fn w := smoothOf _ _ (scaled_models A.hx (w.modelX (unscale A.μy y)))
    level _ := rfl
    pos := div_nonneg A.hxx A.hx.le
    fee := price_pos _
    read x := (Read.query (raw X Y A) 2 (pair (unscale A.μx x) (unscale A.μy y))).map
      (fun z ↦ (1/√A.μx) • z.fst) }
  right x := {
    fn w := smoothOf _ _ (scaled_models A.hy (w.modelY (unscale A.μx x)))
    level _ := rfl
    pos := div_nonneg A.hyy A.hy.le
    fee := price_pos _
    read y := (Read.query (raw X Y A) 2 (pair (unscale A.μx x) (unscale A.μy y))).map
      (fun z ↦ (1/√A.μy) • z.snd) }
  matchVal w x y := add_neg_cancel _
  pos := div_nonneg A.hxy (sqrt_nonneg _)
  crossX w x y v := by
    have h := scaled_bound A.hx A.hy w.lip_x x x y v
    rw [sub_self,norm_zero,mul_zero,zero_add] at h
    exact h
  crossY w x u y := by
    have h := scaled_bound (gx := fun y x ↦ w.gy x y) (D := A.Lyy) (F := A.Lxy)
      A.hy A.hx (fun y x v u ↦ by rw [add_comm]; exact w.lip_y x y u v) y y x u
    rw [sub_self,norm_zero,mul_zero,zero_add,mul_comm A.μy A.μx] at h
    exact h
  read x y := (Read.query (raw X Y A) 2 (pair (unscale A.μx x) (unscale A.μy y))).map
    (fun z ↦ pair ((1/√A.μx) • z.fst) ((1/√A.μy) • z.snd))

end Instance
end Saddle.Oracle
