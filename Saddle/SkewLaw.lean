import Saddle.SkewSlack

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H s : ℝ} {J : Pt d → ℝ}

open Saddle.Quadratic Saddle.Hard.Quad

/-- The probability and the cap are uniform in the positive diagonal slack.
The ambient dimension is allowed to depend on this slack. -/
theorem small_slack (hd : 0 < δ) (hu : δ ≤ 1/2) (hc : δ ≤ c)
    (he : 0 < ε) (he' : ε ≤ 1/2) :
    let q := bilinear c
    let m := chainLength q ε
    let T := Quadratic.budget q ε
    ∃ d : ℕ, Nonempty (ValidFamily d m T (1+2*δ) (1+2*δ) (3*c) ε) := by
  intro q m T
  have hc' := hd.trans_le hc
  obtain ⟨hq,hu',_,_⟩ := bilinear_parameters hc'
  obtain ⟨hm,hk,ht⟩ := Quadratic.hidden_tail hq hu' he he'
  let p := profile q 1 m
  have hr : 0 < ‖p‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hh := congrArg (fun z : Pt (m+1) ↦ z.fst ⟨0,by omega⟩) hz
    change q^0 = (0:ℝ) at hh
    norm_num at hh
  have htail : 2*ε^2*‖p‖^2 < mass (2*T) p := by
    have hp := skew_mass q m 0
    rw [mass,Nat.Ico_zero_eq_range,energy] at hp
    rw [show ‖p‖^2 = _ from hp,skew_mass]
    linarith only [show 2*ε^2*∑ i ∈ range (m+1), (q^i)^2 <
      ∑ i ∈ Ico (2*T) (m+1), (q^i)^2 from ht]
  let F := Q (skew q m) (skew q m)
  have hg := skew_ok hc' m
  have hs : SaddleAt F p :=
    coord_saddle hg (by rw [skew_eq];exact (stationary_profiles hq hu' hm).1)
  obtain ⟨H,hH,ho⟩ := precise_radii hg hd hu hc (skew_flat hc' m) p
  let η := q^m/(2*exp H)
  have hp : 0 < q := hq
  have hη : 0 < η := by unfold η;positivity
  have hgap : η^2*exp (2*H) < mass m p := by
    rw [skew_mass,show Ico m (m+1) = {m} by ext;simp,sum_singleton,two_mul H,exp_add]
    unfold η;field_simp;norm_num
  obtain ⟨A,hA,hsm⟩ := ho η hη
  have hT : T ≤ m := by change 2*T ≤ m at hk;omega
  obtain ⟨d,hdim,hf⟩ := finite_family (hr.trans hA) hH hη hT he he' (residual F) p hr htail
  let s := (2-δ)⁻¹
  let U := localize (d:=d) A H η (residual F)
  have hU (u : World d) (n : ℕ) : ContDiff ℝ n (U u) :=
    sm_embedded (hr.trans hA) hH hη (res_sm hg n) u
  refine ⟨d,⟨⟨fun u ↦ scaledPay s (U u),p,hr,hsm d hdim,
    fun u ↦ saddle_scale (inv_pos.mpr (by linarith : 0 < 2-δ))
      (local_certificate hA hH hη hdim hgap hs u),hdim,?_⟩⟩⟩
  intro ask out
  apply (hf (ask ∘ scaleRecord s) (out ∘ scaleRecord s)).trans
  refine measureReal_mono ?_
  intro u hh
  change _ < ‖out (run (fun _ v ↦ answer (scaledPay s (U v))) ask u T) - plant u p‖
  rw [scale_record hU]
  exact hh

end Sample
end Saddle.Hard
