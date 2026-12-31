import Saddle.DistributionMap

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

open Saddle.Hard.Axis
variable {B : Shape}

def translated (B : Shape) (v : V d) : Full (V d) (V d) B :=
  custom B (fun x ↦ quad B.μx (x-v)) (fun x ↦ B.μx • (x-v))
    (fun x ↦ by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h := (quad_grad B.μx (x-v)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const v)
      exact h)
    (by
      have hh := quad_sc (X:=V d) B.μx
      refine ⟨convex_univ,?_⟩
      intro x _ y _ a b ha hb ht
      have hu := hh.2 (Set.mem_univ (x-v)) (Set.mem_univ (y-v)) ha hb ht
      rw [show (x-v)-(y-v) = x-y by abel,
        show a • (x-v) + b • (y-v) = a • x + b • y - v by
          rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,ht,one_smul]] at hu
      exact hu)
    (fun x y ↦ by
      have hh := quad_lip B.hx.le (x-v) (y-v)
      rw [sub_sub_sub_cancel_right] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right B.hLx (norm_nonneg _)))

theorem random_zero (B : Shape) (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ (d : ℕ) (D : Distribution d 0 B ε), ∀ u, (D.r u).snd = 0 := by
  let B' : Shape := ⟨B.μx,B.μy,4*B.μx,B.Ly,B.Lxy,B.hx,B.hy,
    by linarith [B.hx],B.hLy,B.hxy⟩
  have hx : 4 ≤ B'.Lx/B'.μx := (le_div_iff₀ B.hx).mpr le_rfl
  obtain ⟨t,d,D,hs,_⟩ := random_x B' hx he hu
  have hr (u) : StrictAt B.params (translated B (D.r u).fst).F (D.r u) := by
    intro x y
    change quad B.μx ((D.r u).fst-(D.r u).fst) - quad B.μy y +
        B.μy/2*‖y-(D.r u).snd‖^2 ≤
        quad B.μx ((D.r u).fst-(D.r u).fst)-quad B.μy (D.r u).snd ∧
        quad B.μx ((D.r u).fst-(D.r u).fst)-quad B.μy (D.r u).snd +
        B.μx/2*‖x-(D.r u).fst‖^2 ≤ quad B.μx (x-(D.r u).fst)-quad B.μy (D.r u).snd
    simp [hs,quad]
  have hfail : ∀ ask out : History (V d) → Pt d,
      99/100 ≤ (law d).real {u | 11/10*(ε*distance B.params 0 (D.r u)) <
        distance B.params (out (observations (translated B (D.r u).fst) ask 0)) (D.r u)} :=
    fun _ out ↦ D.failure (fun _ ↦ 0) (fun _ ↦ out [])
  exact ⟨d,⟨fun u ↦ translated B (D.r u).fst,D.r,hr,
    fun _ ↦ (contDiff_const.mul ((contDiff_fst.sub contDiff_const).norm_sq (𝕜:=ℝ))).sub
      (contDiff_const.mul (contDiff_snd.norm_sq (𝕜:=ℝ))),D.pos,hfail⟩,hs⟩

theorem random_first (B : Shape) (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ (T d : ℕ) (D : Distribution d T B ε), (∀ u, (D.r u).snd = 0) ∧
      √(B.Lx/B.μx) * (if 4 ≤ B.Lx/B.μx then 2*log (1/ε) else 1) ≤ 512*((T:ℝ)+1) := by
  split
  next h =>
    obtain ⟨T,d,D,hz,hh⟩ := random_x B h he hu
    exact ⟨T,d,D,hz,by linarith⟩
  next h =>
    obtain ⟨d,D,hz⟩ := random_zero B he hu
    refine ⟨0,d,D,hz,?_⟩
    rw [mul_one]
    apply sqrt_le_iff.mpr;norm_num;linarith

def reverseShape (B : Shape) : Shape :=
  ⟨B.μy,B.μx,B.Ly,B.Lx,B.Lxy,B.hy,B.hx,B.hLy,B.hLx,B.hxy⟩
def turn (z : Pt d) := pair z.snd z.fst
theorem turn_turn (z : Pt d) : turn (turn z) = z := rfl
def reverseFull (w : Full (V d) (V d) (reverseShape B)) : Full (V d) (V d) B where
  F x y := -w.F y x
  gx x y := w.gy y x
  gy x y := w.gx y x
  grad_x _ _ := w.grad_y _ _
  grad_y x y := by simp only [neg_neg];exact w.grad_x _ _
  sc_x _ := w.sc_y _
  sc_y _ := by simp only [neg_neg];exact w.sc_x _
  lip_x _ _ _ _ := by rw [add_comm];exact w.lip_y _ _ _ _
  lip_y _ _ _ _ := by rw [add_comm];exact w.lip_x _ _ _ _

theorem turn_distance (B : Shape) (z r : Pt d) :
    distance B.params z (turn r) = distance (reverseShape B).params (turn z) r := by
  rw [distance,distance,add_comm];rfl

def Distribution.flip (D : Distribution d T (reverseShape B) ε) : Distribution d T B ε where
  w u := reverseFull (D.w u)
  r u := turn (D.r u)
  smooth u := by
    have h := D.smooth u
    unfold SmoothPayoff at h ⊢
    exact (h.comp (contDiff_snd.prodMk contDiff_fst)).neg
  saddle u := by
    intro x y
    have hh := D.saddle u y x
    simp only [Shape.params,reverseShape,reverseFull,turn,pair] at hh ⊢
    constructor <;> linarith! only [hh]
  pos u := by rw [turn_distance];exact D.pos u
  failure ask out := by
    let new : Recode d := fun _ f v ↦ (-f,turn v)
    have ht (u) := redo_exact turn new (D.w u) (reverseFull (D.w u)) (fun _ ↦ rfl) ask T
    have he := D.failure (turn ∘ ask ∘ redo new ask) (turn ∘ out ∘ redo new ask)
    simp only [Function.comp_apply,ht] at he
    simp only [turn_distance]
    exact he

theorem random_second (B : Shape) (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ (T d : ℕ) (D : Distribution d T B ε), (∀ u, (D.r u).fst = 0) ∧
      √(B.Ly/B.μy) * (if 4 ≤ B.Ly/B.μy then 2*log (1/ε) else 1) ≤ 512*((T:ℝ)+1) := by
  obtain ⟨t,d,D,hz,hb⟩ := random_first (reverseShape B) he hu
  exact ⟨t,d,D.flip,hz,hb⟩
end Sample
end Saddle.Hard
