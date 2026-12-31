import Saddle.CutClass
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace ContDiff
open Saddle.Resisting Saddle.Oracle Saddle.Simulation Saddle.Chain
variable {d m k i j : ℕ} {a b c η H A : ℝ}

/-- Lemma 9.2. The cutoff, radii, shape and canonical residual are all chosen before
either target Hilbert space, its dimension, or its isometric embedding. -/
theorem paper_cut (D : Design) {θ ψ : ℝ} (hθ : 1 ≤ θ) (hψ : 1 ≤ ψ)
    (hs : 1 ≤ D.n*θ/ψ) (ht : 1 ≤ D.n*ψ/θ) :
    ∃ (η R : ℝ) (f : Pt (D.size+1) → ℝ) (ξ : ℝ → ℝ) (B : Shape),
      0 < η ∧ 0 < R ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ ξ ∧
      (∀ t, R ≤ t → ξ t = 0) ∧ (∀ t, |t| ≤ ‖center D‖ → ξ t = 1) ∧
      (∀ k < D.size, ∀ z, ‖z - cut k z‖ < η → f =ᶠ[𝓝 z] f ∘ cut (k+1)) ∧
      B.μx = 1 ∧ B.μy = 1 ∧ B.Lx = 3*D.diag θ ψ ∧ B.Ly = 3*D.diag ψ θ ∧
      B.Lxy = 3*D.mix ∧
      ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
        [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
        (U : V (D.size+1) →ₗᵢ[ℝ] X) (W : V (D.size+1) →ₗᵢ[ℝ] Y),
        ∃ w : Full X Y B, w.F = localFormula ξ f U W ∧
          ContDiff ℝ ∞ (fun z : X × Y ↦ w.F z.1 z.2) ∧
          StrictAt B.params w.F (planted U W (center D)) := by
  have hmix : 1 ≤ D.mix := by
    unfold Design.mix
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) D.hc.one) (by linarith [D.hn])
  have hg := D.good hθ hψ hs ht
  have hflat := flat_of_support hg (fun _ x y hx hy ↦
    ⟨D.support θ ψ x y hx hy,D.support ψ θ y x hy hx⟩)
  obtain ⟨H,hH,hw⟩ := radii hg (D.diag_ge hs) (D.diag_ge ht) hmix hflat (center D)
  let η := small D H
  obtain ⟨hη,hcut⟩ := small_ok D H
  obtain ⟨A,hA,hc⟩ := hw _ hη
  have ha := (center_pos D).trans hA
  let g := residual (D.F θ ψ)
  refine ⟨η,radius A H,stage (cutoff η H) g D.size,fun t ↦ cutoff A H (t^2),
    triple (D.diag_ge hs) (D.diag_ge ht) hmix,hη,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · unfold radius; positivity
  · exact contDiff_infty.mpr fun l ↦ sm_stage hη hH (res_sm hg l) _
  · exact contDiff_infty.mpr fun l ↦ (cutoff_smooth (n := l) ha hH).comp
      (show ContDiff ℝ l (fun t : ℝ ↦ t^2) by fun_prop)
  · intro t h
    exact outside ha hH ((Real.sqrt_le_iff).mp h).2
  · intro t h
    apply inside ha hH
    simpa using pow_le_pow_left₀ (abs_nonneg _) (h.trans hA.le) 2
  · intro k hk z hz
    have hu : mass k z < η^2 := by
      rw [mass_norm]
      exact pow_lt_pow_left₀ hz (norm_nonneg _) (by decide)
    filter_upwards [(sm_mass (n := 1) k).continuous.continuousAt.eventually
      (gt_mem_nhds hu)] with v hv
    exact local_tail (fun _ h ↦ inside hη hH h.le) g hk v hv
  · intro X Y _ _ _ _ _ _ _ _ U W
    exact arbitrary_embedding (D.diag_ge hs) (D.diag_ge ht) hmix
      (fun n hd ↦ hc n hd (1,1))
      (fun _ hd ↦ local_certificate hA hH hη hd hcut (center_saddle D hθ hψ hs ht) (1,1)) U W

end Saddle.Hard.Sample
