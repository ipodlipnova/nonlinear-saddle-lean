import Saddle.WLBase

/-! Quadratic distributions on an exact Euclidean sphere, including the two
diagonal lower bounds and the constant lower bound for zero calls. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Finset Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Hard.Rotation Saddle.Quadratic
open scoped ENNReal RealInnerProductSpace ContDiff
variable {n m T : ℕ} {B : Shape} {H : Band m} {a b : V m} {ε : ℝ}
local instance WLDiagMS (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance WLDiagBS (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

private theorem lin_smooth (A : Coeff m) (x : GroupR m n) :
    ContDiff ℝ ∞ (linearPart A x) := by
  let L : V (m*n) →ₗ[ℝ] V (m*n) := {
    toFun := linearPart A x
    map_add' := by
      intro u v
      have hh := lin_sub A x (u+v) v
      rw [add_sub_cancel_right] at hh
      exact (sub_eq_iff_eq_add.mp hh.symm)
    map_smul' := by
      intro t u
      apply (parts x).injective
      simp only [linearPart,map_smul,LinearEquiv.apply_symm_apply,RingHom.id_apply]
      funext i
      simp only [applyBand,Pi.smul_apply,smul_sum]
      apply sum_congr rfl
      intro j _
      split <;> simp [smul_comm t]
  }
  exact L.toContinuousLinearMap.contDiff

/-- A tridiagonal chain with a strict Euclidean tail margin yields a fixed-radius law. -/
theorem wl_band (h : BandClass B H) (hs : Center H a b) (hr : 0 < ‖pair a b‖)
    (_he : 0 < ε) (ht : 2*ε^2*‖pair a b‖^2 < massFrom T a + massFrom T b) :
    HasRadius B ε T := by
  obtain ⟨n,e,_,hc,hp⟩ := paper_band h hs T
  refine ⟨m*n, ‖pair a b‖, hr, GroupR m n, inferInstance, haar _, inferInstance,
    ⟨⟨bandTask h e, fun x ↦ pole e x a b, fun x ↦ (hc x).1, ?_,
      fun x ↦ (hc x).2, band_meas H e, pole_meas e a b, ?_⟩⟩⟩
  · intro x
    unfold SmoothPayoff
    change ContDiff ℝ ∞ (fun z : V (m*n) × V (m*n) ↦ objectiveB H e x z.1 z.2)
    unfold objectiveB gxB gyB
    have hl := fun A : Coeff m ↦ lin_smooth A x
    refine contDiff_const.add (ContDiff.div_const (ContDiff.sub
      (ContDiff.inner ℝ ?_ contDiff_fst) (ContDiff.inner ℝ ?_ contDiff_snd)) _)
    · exact ((((hl _).comp contDiff_fst).add ((hl _).comp contDiff_snd)).add
        contDiff_const).add contDiff_const
    · exact ((((hl _).comp contDiff_fst).add ((hl _).comp contDiff_snd)).add
        contDiff_const).add contDiff_const
  · intro p hm
    apply (hp p ((joint_iff_finite _).mp hm)).trans
    refine measureReal_mono ?_
    intro x hx
    dsimp only [Set.mem_ofPred_eq] at hx ⊢
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    exact lt_of_lt_of_le (by nlinarith only [ht, sq_nonneg (ε*‖pair a b‖)]) hx

end Saddle.Hard.Sample
