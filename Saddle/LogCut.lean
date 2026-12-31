import Saddle.SmoothCut

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


structure Caps (a b : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  d1 : ∀ t, |deriv smoothTransition t| ≤ a
  d2 : ∀ t, |deriv (deriv smoothTransition) t| ≤ b

theorem finite_caps : ∃ a b, Caps a b := by
  have hs : ContDiff ℝ (0+1+1 : WithTop ℕ∞) smoothTransition :=
    smoothTransition.contDiff (n:=2)
  have hc := hs.deriv'.continuous
  have hd := hs.deriv'.deriv'.continuous
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Set.Icc (0:ℝ) 1) hc.continuousOn
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Set.Icc (0:ℝ) 1) hd.continuousOn
  have hz (t : ℝ) (ht : t ∉ Set.Icc (0:ℝ) 1) :
      deriv smoothTransition t = 0 ∧ deriv (deriv smoothTransition) t = 0 := by
    have hh : ∃ v, smoothTransition =ᶠ[𝓝 t] fun _ ↦ v := by
      simp only [Set.mem_Icc,not_and_or,not_le] at ht
      rcases ht with ht|ht
      · refine ⟨0,?_⟩
        filter_upwards [gt_mem_nhds ht] with x hx
        exact smoothTransition.zero_of_nonpos (le_of_lt hx)
      · refine ⟨1,?_⟩
        filter_upwards [lt_mem_nhds ht] with x hx
        exact smoothTransition.one_of_one_le (le_of_lt hx)
    obtain ⟨v,hv⟩ := hh
    simp [hv.deriv_eq,hv.deriv.deriv_eq]
  refine ⟨max 0 a,max 0 b,le_max_left _ _,le_max_left _ _,?_,?_⟩
  · intro t
    by_cases h : t ∈ Set.Icc (0:ℝ) 1
    · exact le_max_of_le_right (by simpa using ha t h)
    · rw [(hz t h).1,abs_zero];exact le_max_left _ _
  · intro t
    by_cases h : t ∈ Set.Icc (0:ℝ) 1
    · exact le_max_of_le_right (by simpa using hb t h)
    · rw [(hz t h).2,abs_zero];exact le_max_left _ _

theorem transition_deriv (t : ℝ) : HasDerivAt smoothTransition (deriv smoothTransition t) t :=
  ((smoothTransition.contDiff (n:=1)).differentiable (by simp) _).hasDerivAt

theorem transition_d2 (t : ℝ) : HasDerivAt (deriv smoothTransition)
    (deriv (deriv smoothTransition) t) t := by
  have hs : ContDiff ℝ (1+1 : WithTop ℕ∞) smoothTransition := smoothTransition.contDiff (n:=2)
  exact (hs.deriv'.differentiable (by simp) _).hasDerivAt

variable {a b A H : ℝ}
def logarg (A H t : ℝ) := log (t/A^2)/(2*H)

theorem log_first {f : ℝ → ℝ} {c t : ℝ} (hf : HasDerivAt f c t) (ha : 0 < A) (hh : 0 < H)
    (ht : 0 < f t) :
    HasDerivAt (fun x ↦ logarg A H (f x)) (c/(f t)/(2*H)) t := by
  have h := (((hf.div_const (A^2)).log (by positivity)).div_const (2*H))
  convert! h using 1
  field_simp

theorem cutoff_first {f : ℝ → ℝ} {c t : ℝ} (hf : HasDerivAt f c t) (ha : 0 < A)
    (hh : 0 < H) (ht : 0 < f t) :
    HasDerivAt (fun x ↦ cutoff A H (f x))
      (-(deriv smoothTransition (logarg A H (f t))*(c/f t/(2*H)))) t := by
  have h := ((transition_deriv _).comp t (log_first hf ha hh ht)).const_sub 1
  apply h.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds ht)] with x hx
  rw [cutoff,if_neg (not_le_of_gt hx)]
  rfl

theorem cutoff_second {f : ℝ → ℝ} (hf : Jet f a b) (ha : 0 < A)
    (hh : 0 < H) (ht : 0 < f 0) :
    let t := logarg A H (f 0)
    let v := a/f 0/(2*H)
    let w := (b*f 0 - a*a)/(f 0)^2/(2*H)
    HasDerivAt (deriv (fun x ↦ cutoff A H (f x)))
      (-(deriv (deriv smoothTransition) t*v*v + deriv smoothTransition t*w)) 0 := by
  intro t v w
  have hv : HasDerivAt (fun s ↦ deriv f s / f s /(2*H)) w 0 := by
    have hu := (hf.second.fun_div hf.first ht.ne').div_const (2*H)
    rw [hf.first.deriv] at hu
    exact hu
  have hs := (((transition_d2 t).comp 0 (log_first hf.first ha hh ht)).fun_mul hv).neg
  simp only [Function.comp_apply,hf.first.deriv] at hs
  apply hs.congr_of_eventuallyEq
  filter_upwards [hf.first.continuousAt.eventually (lt_mem_nhds ht)] with x hx
  exact (cutoff_first (hf.diff x).hasDerivAt ha hh hx).deriv

end Sample
end Saddle.Hard
