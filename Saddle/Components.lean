import Saddle.SoloCount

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

def Xshape (A : Params) : Shape :=
  ⟨A.μx,A.μy,A.Lf,A.μy,0,A.hx,A.hy,A.hf,le_rfl,le_rfl⟩
def Yshape (A : Params) : Shape :=
  ⟨A.μy,A.μx,A.Lg,A.μx,0,A.hy,A.hx,A.hg,le_rfl,le_rfl⟩
def left (A : Params) : Port E :=
  ⟨0,fun z ↦ pair z.fst 0,fun t ↦ pair t.fst 0,
    fun i z ↦ if i = 1 then pair 0 (A.μy • z.snd) else 0⟩
def right (A : Params) : Port E :=
  ⟨1,fun z ↦ pair z.snd 0,fun t ↦ pair 0 t.fst,
    fun i z ↦ if i = 0 then pair (A.μx • z.fst) 0 else 0⟩

def onlyF (w : Full E E (Xshape A)) : Instance E E A :=
  silent A (fun x ↦ w.F x 0) (quad A.μy) (fun x ↦ w.gx x 0) (A.μy • ·)
    (w.grad_x 0) (quad_grad _) (w.sc_x 0) (quad_sc _)
    (fun x y ↦ by simpa [Xshape] using w.lip_x x 0 y 0)
    (fun x y ↦ (quad_lip A.hy.le x y).trans (mul_le_mul_of_nonneg_right A.hg (norm_nonneg _)))

def onlyG (w : Full E E (Yshape A)) : Instance E E A :=
  silent A (quad A.μx) (fun x ↦ w.F x 0) (A.μx • ·) (fun x ↦ w.gx x 0)
    (quad_grad _) (w.grad_x 0) (quad_sc _) (w.sc_x 0)
    (fun x y ↦ (quad_lip A.hx.le x y).trans (mul_le_mul_of_nonneg_right A.hf (norm_nonneg _)))
    (fun x y ↦ by simpa [Yshape] using w.lip_x x 0 y 0)

def Expensive (A : Params) (d : ℕ) (i : Id) (price : ℝ) :=
  ∀ p : Tree (V d), ∃ (w : Instance (V d) (V d) A) (r : Point (V d)),
    let o := Instance.oracle A w
    (∀ x y, w.G x y = 0) ∧ SaddleAt w.objective r ∧
    (distance A (p.run o) r ≤ 1/2 * distance A 0 r → price ≤ 64*(p.count o i : ℝ))

theorem f_lower (A : Params) : ∃ d : ℕ, Expensive A d 0 √(A.Lf/A.μx) := by
  obtain ⟨d,h⟩ := forced (Xshape A)
  refine ⟨d,?_⟩
  intro p
  obtain ⟨w,r,h0,hr,hc⟩ := h (left A) p
  have he : Instance.oracle A (onlyF w) = (left A).answer w := by
    funext i z;fin_cases i <;> rfl
  refine ⟨onlyF w,r,fun _ _ ↦ rfl,?_,?_⟩
  · intro x y
    have hu := (hr x 0).2
    rw [h0] at hu
    change w.F r.fst 0 + 0 - quad A.μy y ≤ w.F r.fst 0 + 0 - quad A.μy r.snd ∧
      w.F r.fst 0 + 0 - quad A.μy r.snd ≤ w.F x 0 + 0 - quad A.μy r.snd
    rw [h0]
    constructor <;> linarith only [hu,quad_min A.hy y]
  · rw [he]
    intro hu
    apply hc
    let z := p.run ((left A).answer w)
    have hle : distance (Xshape A).params ((left A).pre z) r ≤ distance A z r := by
      change √(A.μx * ‖z.fst-r.fst‖^2 + A.μy * ‖0-r.snd‖^2) ≤ _
      unfold distance;rw [h0,sub_self,norm_zero]
      exact sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z.snd-0‖]) A.hy.le))
    exact hle.trans hu

theorem g_lower (A : Params) : ∃ d : ℕ, Expensive A d 1 √(A.Lg/A.μy) := by
  obtain ⟨d,h⟩ := forced (Yshape A)
  refine ⟨d,?_⟩
  intro p
  obtain ⟨w,r,h0,hr,hc⟩ := h (right A) p
  have he : Instance.oracle A (onlyG w) = (right A).answer w := by
    funext i z;fin_cases i <;> rfl
  refine ⟨onlyG w,pair 0 r.fst,fun _ _ ↦ rfl,?_,?_⟩
  · intro x y
    have hu := (hr y 0).2
    rw [h0] at hu
    change quad A.μx (0:V d) + 0 - w.F y 0 ≤ quad A.μx (0:V d)+0-w.F r.fst 0 ∧
      quad A.μx (0:V d)+0-w.F r.fst 0 ≤ quad A.μx x + 0 - w.F r.fst 0
    constructor <;> linarith only [hu,quad_min A.hx x]
  · rw [he]
    intro hu
    apply hc
    let z := p.run ((right A).answer w)
    have hle : distance (Yshape A).params ((right A).pre z) r ≤ distance A z (pair 0 r.fst) := by
      change √(A.μy * ‖z.snd-r.fst‖^2 + A.μx * ‖0-r.snd‖^2) ≤
        √(A.μx * ‖z.fst-0‖^2 + A.μy * ‖z.snd-r.fst‖^2)
      rw [h0,sub_self,norm_zero,add_comm]
      exact sqrt_le_sqrt (add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z.fst-0‖]) A.hx.le) le_rfl)
    have hd : distance A 0 (pair (0:V d) r.fst) = distance (Yshape A).params 0 r := by
      change √(A.μx * ‖(0:V d)-0‖^2 + A.μy * ‖0-r.fst‖^2) =
        √(A.μy * ‖0-r.fst‖^2 + A.μx * ‖0-r.snd‖^2)
      rw [h0,add_comm]
    rw [← hd]
    exact hle.trans hu
end Axis
end Saddle.Hard
