import Saddle.Components

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

open Saddle.Oracle Saddle.Resisting Saddle.Normalization
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {B : Shape} {μ ν L H : ℝ} {F : E → E → ℝ} {g h : E → E → E}

namespace Axis
open Saddle.Energy
variable {A : Params}

def combined (A : Params) : Shape :=
  ⟨A.μx,A.μy,A.μx+A.Lxx,A.μy+A.Lyy,A.Lxy,A.hx,A.hy,
    le_add_of_nonneg_right A.hxx,le_add_of_nonneg_right A.hyy,A.hxy⟩

def loosen (w : Full E E (combined A)) : Instance E E A :=
  let v := w.separate
  { f := v.f
    g := v.g
    G := v.G
    df := v.df
    dg := v.dg
    gx := v.gx
    gy := v.gy
    grad_f := v.grad_f
    grad_g := v.grad_g
    grad_x := v.grad_x
    grad_y := v.grad_y
    sc_f := v.sc_f
    sc_g := v.sc_g
    cv_x := v.cv_x
    cv_y := v.cv_y
    lip_f := fun x y ↦ (v.lip_f x y).trans (mul_le_mul_of_nonneg_right A.hf (norm_nonneg _))
    lip_g := fun x y ↦ (v.lip_g x y).trans (mul_le_mul_of_nonneg_right A.hg (norm_nonneg _))
    lip_x := fun x y u z ↦ by simpa [combined,Shape.params] using v.lip_x x y u z
    lip_y := fun x y u z ↦ by simpa [combined,Shape.params] using v.lip_y x y u z }

def scaleOf (A : Params) (ε : ℝ) :=
  factor (1+A.Lxx/A.μx) (1+A.Lyy/A.μy) (A.Lxy/√(A.μx*A.μy)) ε

theorem transfer (A : Params) (ε : ℝ) :
    couplingCost (combined A) = Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy ∧
    multiplier (combined A) ε = scaleOf A ε := by
  simp only [couplingCost,combined,multiplier,scaleOf,add_div,div_self A.hx.ne',
    div_self A.hy.ne',add_sub_cancel_left,Budgets.unnormalize A.Lxy A.hx A.hy A.hxx A.hyy,and_self]

/-- Exactly the same input parameters, counters and accuracy criterion as in
Instance.simultaneous. Only counter 2 is charged, with known objectives. -/
theorem G_lower : ∃ L : ℝ, 0 < L ∧ ∀ (A : Params) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    ∃ d : ℕ, ∀ p : Tree (V d), ∃ (w : Instance (V d) (V d) A) (r : Point (V d)),
      let o := Instance.oracle A w
      w.f = quad A.μx ∧ w.g = quad A.μy ∧ SaddleAt w.objective r ∧
      (distance A (p.run o) r ≤ ε * distance A 0 r →
        Budgets.originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy * scaleOf A ε ≤
          L * p.count o 2) := by
  obtain ⟨L,hL,h⟩ := coupling_lower
  refine ⟨L,hL,?_⟩
  intro A ε he he'
  obtain ⟨d,h'⟩ := h (combined A) ε he he'
  refine ⟨d,?_⟩
  intro p
  obtain ⟨w,r,hr,hc⟩ := h' p
  refine ⟨loosen w,r,rfl,rfl,hr,?_⟩
  rw [← (transfer A ε).1,← (transfer A ε).2]
  exact hc

def testFamily (t : ℝ) : Params :=
  ⟨1,1,1,1,t^4,t^4,t^2,by norm_num,by norm_num,le_rfl,le_rfl,by positivity,by positivity,by positivity⟩

theorem gap {t : ℝ} (ht : 1 ≤ t) :
    Budgets.originalTarget 1 1 (t^4) (t^4) (t^2) = 1+t^2+t^2+t^3 := by
  have hp : 0 ≤ t := by linarith
  have he : √(t^4) = t^2 := by rw [show t^4 = (t^2)^2 by ring,sqrt_sq (sq_nonneg _)]
  rw [Budgets.originalTarget,max_self,div_one,he,mul_one,sqrt_one,div_one,div_one,
    sqrt_mul_self (by positivity),show t^2*t^4 = (t^3)^2 by ring,sqrt_sq (by positivity)]

/-- No fixed multiple of 1+sqrt(max X Y)+c suffices for a halving. -/
theorem no_root (C : ℝ) (hc : 0 < C) :
    ∃ t : ℝ, 1 ≤ t ∧ ∃ d : ℕ, ∀ p : Tree (V d),
      ∃ (w : Instance (V d) (V d) (testFamily t)) (r : Point (V d)),
      let o := Instance.oracle (testFamily t) w
      w.f = quad 1 ∧ w.g = quad 1 ∧ SaddleAt w.objective r ∧
      (distance (testFamily t) (p.run o) r ≤ 1/2 * distance (testFamily t) 0 r →
        C*(1+t^2+t^2) < (p.count o 2 : ℝ)) := by
  obtain ⟨L,hL,h⟩ := G_lower
  let t := 1+3*L*C
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have he : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨d,hd⟩ := h (testFamily t) _ he le_rfl
  refine ⟨t,ht,d,?_⟩
  intro p
  obtain ⟨w,r,hf,hg,hr,hp⟩ := hd p
  refine ⟨w,r,hf,hg,hr,?_⟩
  intro hacc
  have hh := hp hacc
  have hs : 1 ≤ scaleOf (testFamily t) (1/2) := (factor_bounds _ _ _ he le_rfl).1
  change Budgets.originalTarget 1 1 (t^4) (t^4) (t^2) * _ ≤ _ at hh
  rw [gap ht] at hh
  have hpos : 0 ≤ t := by linarith
  have hmin : 1+t^2+t^2+t^3 ≤ _ := (le_mul_of_one_le_right (by positivity) hs).trans hh
  apply lt_of_mul_lt_mul_left _ hL.le
  apply lt_of_lt_of_le _ hmin
  have ht' : 3*L*C < t := by unfold t;linarith
  have hq : 1+t^2+t^2 ≤ 3*t^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hq (mul_pos hL hc).le,
    mul_lt_mul_of_pos_right ht' (by nlinarith : 0 < t^2),sq_nonneg t]

end Axis
end Saddle.Hard
