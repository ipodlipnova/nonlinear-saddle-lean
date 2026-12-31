import Saddle.Euclidean

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

/-! A section with controlled second derivatives on lines has both quadratic
models. This also produces the full gradient Lipschitz bound in the original norm. -/
theorem translate_jet {f : ℝ → ℝ} {a b t : ℝ} (hd : Differentiable ℝ f)
    (hj : Jet (fun s ↦ f (t+s)) a b) : HasDerivAt (deriv f) b t := by
  have he : deriv (fun s ↦ f (t+s)) = fun s ↦ deriv f (t+s) := by
    funext s
    have hh := (hd _).hasDerivAt.comp s ((hasDerivAt_id' s).const_add t)
    simpa [Function.comp_def] using hh.deriv
  have h := hj.second
  rw [he] at h
  have hk : HasDerivAt (fun s ↦ deriv f (t+s)) b (t-t) := by simpa using h
  have hm := hk.comp (h := fun s ↦ s-t) t ((hasDerivAt_id' t).sub_const t)
  simpa [Function.comp_def] using hm

theorem scalar_models {f : ℝ → ℝ} {l u : ℝ} (hd : Differentiable ℝ f)
    (h : ∀ t, ∃ d, HasDerivAt (deriv f) d t ∧ l ≤ d ∧ d ≤ u) :
    f 0 + deriv f 0 + l/2 ≤ f 1 ∧ f 1 ≤ f 0 + deriv f 0 + u/2 := by
  choose d hd' hb using h
  have hm (t : ℝ) (ht : 0 < t) : l*t ≤ deriv f t - deriv f 0 ∧ deriv f t - deriv f 0 ≤ u*t := by
    obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope (deriv f) d ht
      ((continuous_iff_continuousAt.mpr (fun x ↦ (hd' x).continuousAt)).continuousOn)
      (fun x _ ↦ hd' x)
    rw [sub_zero,eq_div_iff ht.ne'] at hs
    rw [← hs]
    exact ⟨mul_le_mul_of_nonneg_right (hb s).1 ht.le,mul_le_mul_of_nonneg_right (hb s).2 ht.le⟩
  have hv (k : ℝ) : ∃ t, 0 < t ∧ deriv f t-k*t = f 1-k/2-f 0 := by
    let F := fun t : ℝ ↦ f t - k/2*t^2
    have he (t : ℝ) : HasDerivAt F (deriv f t-k*t) t := by
      have hh := (hd t).hasDerivAt.sub (((hasDerivAt_id' t).pow 2).const_mul (k/2))
      convert! hh using 1
      norm_num
      ring
    obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope F (fun s ↦ deriv f s-k*s) zero_lt_one
      (continuous_iff_continuousAt.mpr (fun x ↦ (he x).continuousAt) |>.continuousOn)
      (fun x _ ↦ he x)
    exact ⟨t,ht.1,by simpa [F] using hh⟩
  obtain ⟨x,hx,hx'⟩ := hv l
  obtain ⟨y,hy,hy'⟩ := hv u
  constructor <;> linarith only [hx',hy',hm x hx,hm y hy]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {μ L : ℝ} {f : X → ℝ} {g : X → X}

theorem line_models (hg : ∀ x, HasGradientAt f (g x) x)
    (h : ∀ x z, ∃ a b, Jet (fun t : ℝ ↦ f (x+t • z)) a b ∧
      μ*‖z‖^2 ≤ b ∧ b ≤ L*‖z‖^2) : Saddle.Normalization.Models f g μ L := by
  intro x y
  let z := y-x
  let F := fun t : ℝ ↦ f (x+t • z)
  have he := Saddle.Oracle.line_derivative hg x z
  have hd : Differentiable ℝ F := fun t ↦ (he t).differentiableAt
  have hm : ∀ t, ∃ d, HasDerivAt (deriv F) d t ∧ μ*‖z‖^2 ≤ d ∧ d ≤ L*‖z‖^2 := by
    intro t
    obtain ⟨a,b,hj,hb⟩ := h (x+t • z) z
    refine ⟨b,translate_jet hd (a := a) ?_,hb⟩
    simpa only [F,add_smul,← add_assoc] using hj
  have hs := scalar_models hd hm
  have h0 : deriv F 0 = ⟪g x,z⟫ := by simpa [F] using (he 0).deriv
  have h1 : F 1 = f y := by simp [F,z]
  rw [h0,h1,show F 0 = f x by simp [F]] at hs
  unfold z at hs
  constructor <;> linarith only [hs]

omit [CompleteSpace X] in
theorem models_strong (h : Saddle.Normalization.Models f g μ L) :
    StrongConvexOn Set.univ μ f := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x + b • y
  have hx : x-z = b • (x-y) := by unfold z; rw [show a = 1-b by linarith]; module
  have hy : y-z = -(a • (x-y)) := by
    unfold z
    rw [show b = 1-a by linarith];module
  have h1 := (h z x).1
  have h2 := (h z y).1
  rw [hx,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hb] at h1
  rw [hy,inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,Real.norm_of_nonneg ha] at h2
  change f z ≤ a*f x + b*f y - a*b*(μ/2*‖x-y‖^2)
  have h3 := congrArg (· * (f z + a*b*(μ/2*‖x-y‖^2))) hab
  linarith only [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb,h3]

omit [CompleteSpace X] in
theorem models_lip (h : Saddle.Normalization.Models f g μ L) (hm : 0 ≤ μ) (hl : 0 ≤ L)
    (x y : X) : ‖g x - g y‖ ≤ L*‖x-y‖ := by
  apply Saddle.Normalization.models_lipschitz (f := f) _ hl
  intro u v
  exact ⟨by linarith only [(h u v).1, mul_nonneg hm (sq_nonneg ‖v-u‖)],(h u v).2⟩

end Saddle.Hard
