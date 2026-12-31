import Saddle.RadiusObjective

/-! Transfer a prescribed radius to each of the two single-objective histories. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open scoped ENNReal
variable {d : ℕ} {A : Params} {R ε : ℝ}

def FixedStart (w : Instance (V d) (V d) A) (R : ℝ) : Prop :=
  ∃ r, SaddleAt w.objective r ∧ distance A 0 r = R

theorem radius_f (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) (hR : 0 < R) :
    AxisHistory A (A.Lf/A.μx) ε fInfo (fun w ↦ w.g = quad A.μy ∧ InfDiff w.f ∧ FixedStart w R) := by
  obtain ⟨T,d,D,hz,hradius,hb⟩ := radius_first (Xshape A) he hu hR
  refine ⟨T,d,hb,?_⟩
  intro Ω _ σ _ P N hp
  let W := fun u ↦ onlyF (D.w u)
  have start (u) : distance A 0 (D.r u) = R := hradius u
  have saddle (u) : SaddleAt (W u).objective (D.r u) := by
    intro x y
    let w := D.w u
    let r := D.r u
    have hr : SaddleAt w.F r := (D.saddle u).unique.1
    have h0 : r.snd = 0 := hz u
    have hu := (hr x 0).2
    rw [h0] at hu
    change w.F r.fst 0 + 0 - quad A.μy y ≤ w.F r.fst 0 + 0 - quad A.μy r.snd ∧
      w.F r.fst 0 + 0 - quad A.μy r.snd ≤ w.F x 0 + 0 - quad A.μy r.snd
    rw [h0]
    constructor <;> linarith only [hu,quad_min A.hy y]
  have free (u) : (W u).g = quad A.μy ∧ InfDiff (W u).f ∧ FixedStart (W u) R :=
    ⟨rfl,smooth_section (w:=D.w u) (D.smooth u),_,saddle u,start u⟩
  have hc : ∃ u, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N (W u) ω : ℝ≥0∞) ∂σ := by
    refine axis_charge (A:=A) D he (left A) id P (fun u ↦ N (W u))
      (fun u ↦ fInfo (W u)) (fun _ _ ↦ rfl) ?_ ?_ ?_
    · intro u;rfl
    · intro u z
      let r := D.r u
      have h0 : r.snd = 0 := hz u
      change √(A.μx * ‖z.fst-r.fst‖^2 + A.μy * ‖0-r.snd‖^2) ≤ distance A z r
      unfold distance;rw [h0,sub_self,norm_zero]
      exact sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z.snd-0‖]) A.hy.le))
    · intro u
      exact hp (W u) _ (fun _ _ ↦ rfl) (free u) (saddle u)
  obtain ⟨u,hu'⟩ := hc
  exact ⟨W u,fun _ _ ↦ rfl,free u,hu'⟩

theorem radius_g (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) (hR : 0 < R) :
    AxisHistory A (A.Lg/A.μy) ε gInfo (fun w ↦ w.f = quad A.μx ∧ InfDiff w.g ∧ FixedStart w R) := by
  obtain ⟨T,d,D,hz,hradius,hb⟩ := radius_first (Yshape A) he hu hR
  refine ⟨T,d,hb,?_⟩
  intro Ω _ σ _ P N hp
  let W := fun u ↦ onlyG (D.w u)
  have start (u) : distance A 0 (pair (0:V d) (D.r u).fst) = R := by
    refine Eq.trans ?_ (hradius u)
    change √(A.μx * ‖(0:V d)-0‖^2 + A.μy * ‖0-(D.r u).fst‖^2) =
      √(A.μy * ‖0-(D.r u).fst‖^2 + A.μx * ‖0-(D.r u).snd‖^2)
    rw [hz,add_comm]
  have saddle (u) : SaddleAt (W u).objective (pair 0 (D.r u).fst) := by
    intro x y
    let w := D.w u
    let r := D.r u
    have hr : SaddleAt w.F r := (D.saddle u).unique.1
    have h0 : r.snd = 0 := hz u
    have hu := (hr y 0).2
    rw [h0] at hu
    change quad A.μx (0:V d) + 0 - w.F y 0 ≤ quad A.μx (0:V d)+0-w.F r.fst 0 ∧
      quad A.μx (0:V d)+0-w.F r.fst 0 ≤ quad A.μx x + 0 - w.F r.fst 0
    constructor <;> linarith only [hu,quad_min A.hx x]
  have free (u) : (W u).f = quad A.μx ∧ InfDiff (W u).g ∧ FixedStart (W u) R :=
    ⟨rfl,smooth_section (w:=D.w u) (D.smooth u),_,saddle u,start u⟩
  have hc : ∃ u, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N (W u) ω : ℝ≥0∞) ∂σ := by
    refine axis_charge (A:=A) D he (right A) (fun z ↦ pair 0 z.fst) P (fun u ↦ N (W u))
      (fun u ↦ gInfo (W u)) (fun _ _ ↦ rfl) ?_ ?_ ?_
    · intro u
      exact (start u).trans (hradius u).symm
    · intro u z
      let r := D.r u
      have h0 : r.snd = 0 := hz u
      change √(A.μy * ‖z.snd-r.fst‖^2 + A.μx * ‖0-r.snd‖^2) ≤
          √(A.μx * ‖z.fst-0‖^2 + A.μy * ‖z.snd-r.fst‖^2)
      rw [h0,sub_self,norm_zero,add_comm]
      exact sqrt_le_sqrt (add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z.fst-0‖]) A.hx.le) le_rfl)
    · intro u
      exact hp (W u) _ (fun _ _ ↦ rfl) (free u) (saddle u)
  obtain ⟨u,hu'⟩ := hc
  exact ⟨W u,fun _ _ ↦ rfl,free u,hu'⟩

namespace Multi

theorem relative_f (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) (hR : 0 < R) :
    Price A 0 ε (objectiveRate (A.Lf / A.μx) ε)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.g = quad A.μy ∧ InfDiff w.f ∧ FixedStart w R) := by
  refine price_axis ?_ (radius_f A he hu hR)
  intro d w h0 hf i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact fixed_g hf.1
  · exact fixed_G h0

theorem relative_g (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) (hR : 0 < R) :
    Price A 1 ε (objectiveRate (A.Lg / A.μy) ε)
      (fun w ↦ (∀ x y, w.G x y = 0) ∧ w.f = quad A.μx ∧ InfDiff w.g ∧ FixedStart w R) := by
  refine price_axis ?_ (radius_g A he hu hR)
  intro d w h0 hg i hi
  fin_cases i
  · exact fixed_f hg.1
  · exact (hi rfl).elim
  · exact fixed_G h0

end Multi
end Saddle.Hard.Sample
