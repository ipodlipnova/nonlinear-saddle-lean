import Saddle.Variance
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Realization on a seed and an infinite iid Gaussian sample tape

Each paid query consumes one entry from the independent sequence. All free
steps leave the sample sequence unchanged. We prove that the expectations of
finite runs on this space coincide with the iterated Gaussian integrals used
in the two-point bound.
-/

noncomputable section
namespace Saddle.Variance
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

abbrev Tape := ℕ → ℝ

/-- Law of an infinite sequence of independent observations. -/
def noise (β : ℝ) (v : ℝ≥0) : Measure Tape :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal (-β) v)

instance (β : ℝ) (v : ℝ≥0) : IsProbabilityMeasure (noise β v) := by
  unfold noise
  infer_instance

/-- Separating the first observation leaves an independent tape with the original law. -/
theorem noise_split (β : ℝ) (v : ℝ≥0) :
    (noise β v).map (fun w ↦ (w 0, fun n ↦ w (n+1))) =
      (gaussianReal (-β) v).prod (noise β v) := by
  have h : iIndepFun (fun i (w : Tape) ↦ w i) (noise β v) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal (-β) v)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have he : IndepFun (fun w : Tape ↦ w 0) (fun w n ↦ w (n+1)) (noise β v) := by
    refine IndepFun.indepFun_process (Y := fun n (w : Tape) ↦ w (n+1))
      (measurable_pi_apply 0) (fun i ↦ measurable_pi_apply _) ?_
    intro J
    have hh := h.indepFun_finset {0} (J.image Nat.succ) (by simp)
      (fun i ↦ measurable_pi_apply i)
    let j0 : ↥({0} : Finset ℕ) := ⟨0, by simp⟩
    let j1 (i : J) : ↥(J.image Nat.succ) := ⟨i.val.succ, Finset.mem_image_of_mem _ i.property⟩
    have m0 : Measurable (fun f : ↥({0} : Finset ℕ) → ℝ ↦ f j0) := by fun_prop
    have m1 : Measurable (fun g : ↥(J.image Nat.succ) → ℝ ↦ fun i : J ↦ g (j1 i)) := by
      exact measurable_pi_lambda _ fun i ↦ measurable_pi_apply (j1 i)
    exact hh.comp m0 m1
  have m0 : Measurable (fun w : Tape ↦ w 0) := measurable_pi_apply 0
  have m1 : Measurable (fun w : Tape ↦ fun n ↦ w (n+1)) :=
    measurable_pi_lambda _ fun n ↦ measurable_pi_apply (n+1)
  rw [he.map_prod_eq_prod_map_map m0.aemeasurable m1.aemeasurable]
  unfold noise
  rw [Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj
    (f := Nat.succ) Nat.succ_injective]

namespace Method
variable {S : Type*} [MeasurableSpace S] (M : Method S)

open scoped Classical in
/-- Pathwise terminal payoff, fees and timeout charge on the sample tape. -/
def run (pay : S → ℝ≥0∞) (fee timeout : ℝ≥0∞) : ℕ → S × Tape → ℝ≥0∞
  | 0, _ => timeout
  | n+1, w =>
    if w.1 ∈ M.halt then pay w.1
    else if w.1 ∈ M.paid then
      run pay fee timeout n (M.update w.1 (w.2 0), fun k ↦ w.2 (k+1)) + fee
    else run pay fee timeout n (M.advance w.1, w.2)

theorem measurable_run {pay : S → ℝ≥0∞} (hp : Measurable pay) (fee timeout : ℝ≥0∞)
    (n : ℕ) : Measurable (M.run pay fee timeout n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [run]
    refine Measurable.ite (M.mh.preimage measurable_fst) (hp.comp measurable_fst)
      (Measurable.ite (M.mp.preimage measurable_fst) ?_ ?_)
    · exact (ih.comp ((M.mu.comp (measurable_fst.prodMk
        ((measurable_pi_apply 0).comp measurable_snd))).prodMk
        (measurable_pi_lambda _ fun k ↦ (measurable_pi_apply (k+1)).comp
          measurable_snd))).add measurable_const
    · exact ih.comp ((M.mf.comp measurable_fst).prodMk measurable_snd)

private theorem paid_integral (β : ℝ) (v : ℝ≥0) {f : S × Tape → ℝ≥0∞}
    (hf : Measurable f) (s : S) :
    (∫⁻ w, f (M.update s (w 0), fun i ↦ w (i+1)) ∂noise β v) =
    ∫⁻ x, ∫⁻ w, f (M.update s x, w) ∂noise β v ∂gaussianReal (-β) v := by
  have hm : Measurable fun u : ℝ × Tape ↦ f (M.update s u.1, u.2) :=
    hf.comp (((M.measurable_update s).comp measurable_fst).prodMk measurable_snd)
  have hx := lintegral_map (μ := noise β v) hm
    (g := fun w ↦ (w 0, fun n ↦ w (n+1))) (by fun_prop)
  rw [noise_split, lintegral_prod _ hm.aemeasurable] at hx
  exact hx.symm

theorem integral_run (β : ℝ) (v : ℝ≥0) {pay : S → ℝ≥0∞} (hp : Measurable pay)
    (fee timeout : ℝ≥0∞) (n : ℕ) (s : S) :
    (∫⁻ w, M.run pay fee timeout n (s, w) ∂noise β v) = M.trunc β v pay fee timeout n s := by
  induction n generalizing s with
  | zero => simp [run, trunc]
  | succ n ih =>
    by_cases hs : s ∈ M.halt
    · simp [run, trunc, hs]
    by_cases hm : s ∈ M.paid
    · simp only [run, trunc, if_neg hs, if_pos hm]
      rw [lintegral_add_right _ (g := fun _ ↦ fee) measurable_const, lintegral_const,
        measure_univ, mul_one, M.paid_integral β v (M.measurable_run hp fee timeout n) s]
      simp_rw [ih]
    · simp only [run, trunc, if_neg hs, if_neg hm, ih]

/-- Joint finite-horizon payoff over seed and observations. -/
theorem joint_run (ρ : Measure S) (β : ℝ) (v : ℝ≥0) {pay : S → ℝ≥0∞} (hp : Measurable pay)
    (fee timeout : ℝ≥0∞) (n : ℕ) :
    (∫⁻ w, M.run pay fee timeout n w ∂ρ.prod (noise β v)) =
      ∫⁻ s, M.trunc β v pay fee timeout n s ∂ρ := by
  rw [lintegral_prod _ (M.measurable_run hp fee timeout n).aemeasurable]
  simp_rw [M.integral_run β v hp]

end Method
end Saddle.Variance
