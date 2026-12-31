import Saddle.Curvature
import Saddle.Failure
import Saddle.FirstOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! First and second derivatives along a line, including the actual four-variable patch. -/
noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

structure Jet (f : ℝ → ℝ) (a b : ℝ) : Prop where
  diff : Differentiable ℝ f
  first : HasDerivAt f a 0
  second : HasDerivAt (deriv f) b 0

namespace Jet
variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem unique (h : Jet f a b) (h' : Jet f c d) : a = c ∧ b = d :=
  ⟨h.first.unique h'.first,h.second.unique h'.second⟩

theorem affine (v w : ℝ) : Jet (fun t ↦ v + t*w) w 0 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ v + s*w) w t := by
    simpa using ((hasDerivAt_id' t).mul_const w).const_add v
  refine ⟨fun t ↦ (hd t).differentiableAt, hd 0, ?_⟩
  rw [show deriv (fun s : ℝ ↦ v+s*w) = fun _ ↦ w from funext fun t ↦ (hd t).deriv]
  exact hasDerivAt_const _ _

theorem const (v : ℝ) : Jet (fun _ ↦ v) 0 0 := by simpa using affine v 0

theorem add (h : Jet f a b) (k : Jet g c d) : Jet (fun t ↦ f t + g t) (a+c) (b+d) := by
  refine ⟨h.diff.add k.diff,h.first.fun_add k.first,?_⟩
  rw [show deriv (fun t ↦ f t + g t) = fun t ↦ deriv f t + deriv g t from
    funext fun t ↦ ((h.diff t).hasDerivAt.fun_add (k.diff t).hasDerivAt).deriv]
  exact h.second.fun_add k.second

theorem sub (h : Jet f a b) (k : Jet g c d) : Jet (fun t ↦ f t - g t) (a-c) (b-d) := by
  refine ⟨h.diff.sub k.diff,h.first.sub k.first,?_⟩
  rw [show deriv (fun t ↦ f t - g t) = fun t ↦ deriv f t - deriv g t from
    funext fun t ↦ ((h.diff t).hasDerivAt.sub (k.diff t).hasDerivAt).deriv]
  exact h.second.sub k.second

theorem mul (h : Jet f a b) (k : Jet g c d) :
    Jet (fun t ↦ f t * g t) (a*g 0 + f 0*c) (b*g 0 + 2*a*c + f 0*d) := by
  refine ⟨h.diff.mul k.diff,h.first.fun_mul k.first,?_⟩
  rw [show deriv (fun t ↦ f t * g t) = fun t ↦ deriv f t * g t + f t * deriv g t from
    funext fun t ↦ ((h.diff t).hasDerivAt.fun_mul (k.diff t).hasDerivAt).deriv]
  have hs := (h.second.fun_mul k.first).fun_add (h.first.fun_mul k.second)
  rw [h.first.deriv,k.first.deriv] at hs
  convert! hs using 1
  ring

theorem scale (h : Jet f a b) (l : ℝ) : Jet (fun t ↦ l*f t) (l*a) (l*b) := by
  simpa using (const l).mul h

theorem sqr (h : Jet f a b) :
    Jet (fun t ↦ f t ^ 2) (2*f 0*a) (2*(a^2+f 0*b)) := by
  simp only [sq]
  convert h.mul h using 1 <;> ring

theorem root (h : Jet f a b) (hp : ∀ t, 0 < f t) :
    Jet (fun t ↦ √(f t)) (a/(2*√(f 0))) ((b/2-(a/(2*√(f 0)))^2)/√(f 0)) := by
  have hd (t : ℝ) := (h.diff t).hasDerivAt.sqrt (hp t).ne'
  have hr := h.first.sqrt (hp 0).ne'
  refine ⟨fun t ↦ (hd t).differentiableAt,hr,?_⟩
  rw [show deriv (fun t ↦ √(f t)) = fun t ↦ deriv f t / (2*√(f t)) from
    funext fun t ↦ (hd t).deriv]
  have hs := h.second.div (hr.const_mul 2) (by have := hp 0; positivity)
  rw [h.first.deriv] at hs
  convert! hs using 1
  have := hp 0
  field_simp

theorem sum {ι : Type} {s : Finset ι} {F : ι → ℝ → ℝ} {A B : ι → ℝ}
    (h : ∀ i ∈ s, Jet (F i) (A i) (B i)) :
    Jet (fun t ↦ ∑ i ∈ s, F i t) (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  have hd (t : ℝ) := HasDerivAt.fun_sum (u := s) (A := F) (A' := fun i ↦ deriv (F i) t)
    (fun i hi ↦ ((h i hi).diff t).hasDerivAt)
  refine ⟨fun t ↦ (hd t).differentiableAt, HasDerivAt.fun_sum (A := F)
    (fun i hi ↦ (h i hi).first),?_⟩
  rw [show deriv (fun t ↦ ∑ i ∈ s, F i t) = fun t ↦ ∑ i ∈ s, deriv (F i) t from
    funext fun t ↦ (hd t).deriv]
  exact HasDerivAt.fun_sum (A := fun i ↦ deriv (F i)) (fun i hi ↦ (h i hi).second)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem along {F : E → ℝ} (h : ContDiff ℝ (2 : ℕ) F) (z v : E) :
    Jet (fun t : ℝ ↦ F (z+t • v)) (fderiv ℝ F z v) (iteratedFDeriv ℝ 2 F z ![v,v]) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ z+s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add z
  have h1 (t : ℝ) := (h.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hd t)
  refine ⟨fun t ↦ (h1 t).differentiableAt,by simpa [Function.comp_def] using h1 0,?_⟩
  rw [show deriv (fun t : ℝ ↦ F (z+t • v)) = fun t : ℝ ↦ fderiv ℝ F (z+t • v) v from
    funext fun t ↦ (h1 t).deriv]
  have hf := (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have he := ((hf _).hasFDerivAt.comp_hasDerivAt 0 (hd 0)).clm_apply (hasDerivAt_const 0 v)
  simpa [iteratedFDeriv_two_apply, Function.comp_def] using he

end Jet
end Saddle.Hard
