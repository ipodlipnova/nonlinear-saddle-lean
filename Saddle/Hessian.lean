import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Saddle.Radial

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

abbrev Ds (F : E → ℝ) (z u : E) := fderiv ℝ F z u
abbrev Hess (F : E → ℝ) (z u v : E) := fderiv ℝ (fderiv ℝ F) z u v
abbrev C2 (F : E → ℝ) := ContDiff ℝ (2 : ℕ) F

theorem hess_jet (hf : C2 F) (z v : E) :
    Jet (fun t : ℝ ↦ F (z+t • v)) (Ds F z v) (Hess F z v v) := by
  simpa only [iteratedFDeriv_two_apply] using! Jet.along hf z v

theorem hess_sym (hf : C2 F) (z u v : E) : Hess F z u v = Hess F z v u :=
  hf.contDiffAt.isSymmSndFDerivAt (by simp) u v

theorem test_deriv (hf : C2 F) (z u v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Ds F (z+s • u) v) (Hess F (z+t • u) u v) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ z+s • u) u t := by
    simpa using ((hasDerivAt_id' t).smul_const u).const_add z
  have hs := (hf.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  have he := ((hs _).hasFDerivAt.comp_hasDerivAt t hd).clm_apply (hasDerivAt_const t v)
  simpa [Function.comp_def] using he

theorem polar (hf : C2 F) (z u v : E) :
    Hess F z (u+v) (u+v)-Hess F z (u-v) (u-v) = 4*Hess F z u v := by
  have he := hess_sym hf z v u
  simp only [Hess,map_add,map_sub,add_apply,sub_apply] at *
  linarith

theorem form_bound (h : E → E → ℝ) (u v : E) (h0 : 0 ≤ M)
    (hp : ∀ s t : ℝ, h (s • u + t • v) (s • u + t • v) -
        h (s • u - t • v) (s • u - t • v) = 4*s*t*h u v)
    (hz : ‖u‖=0 ∨ ‖v‖=0 → h u v = 0)
    (hb : ∀ s t : ℝ, |h (s • u + t • v) (s • u + t • v)| ≤ M*‖s • u + t • v‖^2) :
    |h u v| ≤ M*‖u‖*‖v‖ := by
  by_cases e : ‖u‖ = 0 ∨ ‖v‖ = 0
  · rw [hz e,abs_zero];positivity
  push Not at e
  have hu := lt_of_le_of_ne (norm_nonneg u) (Ne.symm e.1)
  have hv := lt_of_le_of_ne (norm_nonneg v) (Ne.symm e.2)
  have h1 := hb ‖v‖ ‖u‖
  have h2 := hb ‖v‖ (-‖u‖)
  rw [neg_smul,← sub_eq_add_neg] at h2
  have h3 := hp ‖v‖ ‖u‖
  have h4 := parallelogram_law_with_norm ℝ (‖v‖ • u) (‖u‖ • v)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hv.le,Real.norm_of_nonneg hu.le] at h4
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*‖v‖*‖u‖)
  rw [← abs_of_pos (by positivity : 0 < 4*‖v‖*‖u‖),← abs_mul,← h3,
    abs_of_pos (by positivity : 0 < 4*‖v‖*‖u‖)]
  apply (abs_sub _ _).trans
  linarith only [h1,h2,congrArg (M*·) h4]

theorem polarized_bound (hf : C2 F) (hm : 0 ≤ M)
    (h : ∀ z v, |Hess F z v v| ≤ M*‖v‖^2) (z u v : E) :
    |Hess F z u v| ≤ M*‖u‖*‖v‖ := by
  refine form_bound (Hess F z) u v hm ?_ ?_ (fun _ _ ↦ h z _)
  · intro s t;rw [polar hf]
    simp only [Hess,map_smul,smul_apply,smul_eq_mul];ring
  · simp only [norm_eq_zero]
    rintro (rfl|rfl) <;> simp [Hess]

theorem mvt (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t) :
    ∃ t, 0 < t ∧ t < 1 ∧ f 1 - f 0 = g t := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (continuous_iff_continuousAt.mpr (fun x ↦ (h x).continuousAt) |>.continuousOn)
    (fun x _ ↦ h x)
  exact ⟨t,ht.1,ht.2,by simpa using he.symm⟩

theorem diff_bound (hf : C2 F) (h : ∀ x u v, |Hess F x u v| ≤ M*‖u‖*‖v‖) (x y v : E) :
    |Ds F x v-Ds F y v| ≤ M*‖x-y‖*‖v‖ := by
  obtain ⟨t,_,_,ht⟩ := mvt _ _ (test_deriv hf y (x-y) v)
  simp only [one_smul,add_sub_cancel,zero_smul,add_zero] at ht
  rw [ht];exact h _ _ _
end Sample
end Saddle.Hard
