import Saddle.SlideTransfer

/-!
# K.4 for an arbitrary number of levels

The integrable majorant records all the random node payments in order. It
controls the full pathwise certificate even before taking expectations.
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
open MeasureTheory
variable {X Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At every loop prefix the certificate is bounded by an integrable random
variable whose expectation is paid by the remaining model and noise budget. -/
theorem Exec.certificate {ps : List (Pair X)} {i : ℕ} {r b H : ℝ}
    {o a y : Ω → X} {W D : Ω → ℕ → X} (h : Exec μ ps i r b H o a W D y) (u : X)
    (hr : 0 < r) (hb : 0 < b) (hH : 0 ≤ H) (hrb : 1 ≤ r*b)
    (ho : MemLp o 2 μ) (ha : MemLp a 2 μ) (hw : Warm μ W) :
    ∃ U : Ω → ℝ, Integrable U μ ∧ (∫ ω, U ω ∂μ) ≤ progress ps i * remaining ps ∧
      ∀ᵐ ω ∂μ, cert ps i r b H (o ω) (a ω) (W ω) (D ω) (y ω) u ≤ U ω := by
  induction h with
  | leaf hh =>
    refine ⟨fun _ ↦ 0,integrable_const _,by simp [remaining],ae_of_all _ fun ω ↦ ?_⟩
    exact (leaf_cert hh _ _ _ _).le
  | start =>
    refine ⟨fun _ ↦ 0,integrable_const _,by simp [progress,Pair.share,w],ae_of_all _ fun ω ↦ ?_⟩
    exact (start_cert _ _ _ _ _ _ _ _ _).le
  | @step r b H p ps o a W V D m e y i hi prev draw child ih1 ih2 =>
    obtain ⟨U,hU,hU',cu⟩ := ih1 hr hb hH hrb ho ha hw
    obtain ⟨hv,hm⟩ := prev.moments ho ha hw
    obtain ⟨f, hf, hx, _, hg, hn⟩ := draw.valid
    let inst : MeasurableSpace Ω := mΩ
    have hs : MemLp (fun ω ↦ shift r (alpha i) (o ω) (m ω)) 2 μ :=
      ((hm.const_smul (1-alpha i)).const_smul r).add ho
    have hq : MemLp (fun ω ↦ aff (r*alpha i) (shift r (alpha i) (o ω) (m ω))
        (V ω 0)) 2 μ := ((hv 0).const_smul (r*alpha i)).add hs
    have hp := p.g_mem hq (hg.mono hf)
    have hQ := p.q_mem (hv 0)
    have hr' := mul_pos hr (alpha_pos i)
    have hb' := mul_pos hb (w_pos p.hT)
    have hη : 0 < stepSize p r b i := mul_pos hr' (p.gain_pos hb)
    obtain ⟨C,hC,hC',cc⟩ := ih2 hr' hb' (add_nonneg hH hη.le) (p.curvature hrb hi).2
      hs (((ha.add (hp.add hn.sq)).add hQ).sub ((hv 0).const_smul (stepSize p r b i)))
      (fun j ↦ hv (j+1))
    rw [progress_horizon, one_mul] at hC'
    obtain ⟨hP,hP'⟩ := p.payment_mean (r*alpha i) u hn hf hx (hv 0)
    let P := fun ω ↦ payment p (r*alpha i) u (head V ω) (e ω)
    have hCP : Integrable (fun ω ↦ C ω + P ω) μ := hC.add hP
    have hw' : 0 ≤ p.share (i+1) := by unfold Pair.share; positivity
    refine ⟨fun ω ↦ U ω + p.share (i+1) * (C ω + P ω),
      hU.add (hCP.const_mul _), ?_, ?_⟩
    · rw [integral_add hU (hCP.const_mul _), integral_const_mul, integral_add hC hP]
      refine le_trans (add_le_add hU' (mul_le_mul_of_nonneg_left (add_le_add hC' hP') hw')) ?_
      rw [add_comm (remaining ps)]
      exact p.share_fee ps hi
    · filter_upwards [cu,cc,p.quiet hn] with ω h1 h2 hz
      exact (transfer p ps hi hr hb hH hrb (o ω) (a ω) u (m ω) (y ω) (e ω)
        (W ω) (V ω) (D ω) hz).trans (add_le_add h1 (mul_le_mul_of_nonneg_left
          (add_le_add_left h2 _) hw'))

end Saddle.Stochastic.Sliding
