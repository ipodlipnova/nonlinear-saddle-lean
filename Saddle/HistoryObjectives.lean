import Saddle.HistoryAxis

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Saddle.Hard.Axis
open scoped ENNReal
variable {B : Shape} {A : Params}
variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]

open scoped ContDiff in
def InfDiff (f : V d → ℝ) := ContDiff ℝ ∞ f

theorem smooth_section {w : Full (V d) (V d) B} (h : SmoothPayoff w.F) :
    InfDiff (fun x ↦ w.F x 0) := by
  unfold SmoothPayoff at h
  exact h.comp (contDiff_id.prodMk (contDiff_const (c:=(0 : V d))))

theorem smooth_f (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) :
    AxisHistory A (A.Lf/A.μx) ε fInfo (fun w ↦ w.g = quad A.μy ∧ InfDiff w.f) := by
  obtain ⟨T,d,D,hz,hb⟩ := random_first (Xshape A) he hu
  refine ⟨T,d,hb,?_⟩
  intro Ω _ σ _ P N hp
  let W := fun u ↦ onlyF (D.w u)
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
      apply hp (W u) _ (fun _ _ ↦ rfl) ⟨rfl,smooth_section (w:=D.w u) (D.smooth u)⟩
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
  obtain ⟨u,hu'⟩ := hc
  exact ⟨W u,fun _ _ ↦ rfl,⟨rfl,smooth_section (w:=D.w u) (D.smooth u)⟩,hu'⟩

theorem smooth_g (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) :
    AxisHistory A (A.Lg/A.μy) ε gInfo (fun w ↦ w.f = quad A.μx ∧ InfDiff w.g) := by
  obtain ⟨T,d,D,hz,hb⟩ := random_first (Yshape A) he hu
  refine ⟨T,d,hb,?_⟩
  intro Ω _ σ _ P N hp
  let W := fun u ↦ onlyG (D.w u)
  have hc : ∃ u, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N (W u) ω : ℝ≥0∞) ∂σ := by
    refine axis_charge (A:=A) D he (right A) (fun z ↦ pair 0 z.fst) P (fun u ↦ N (W u))
      (fun u ↦ gInfo (W u)) (fun _ _ ↦ rfl) ?_ ?_ ?_
    · intro u
      let r := D.r u
      have h0 : r.snd = 0 := hz u
      change √(A.μx * ‖(0:V d)-0‖^2 + A.μy * ‖0-r.fst‖^2) =
        √(A.μy * ‖0-r.fst‖^2 + A.μx * ‖0-r.snd‖^2)
      rw [h0,add_comm]
    · intro u z
      let r := D.r u
      have h0 : r.snd = 0 := hz u
      change √(A.μy * ‖z.snd-r.fst‖^2 + A.μx * ‖0-r.snd‖^2) ≤
          √(A.μx * ‖z.fst-0‖^2 + A.μy * ‖z.snd-r.fst‖^2)
      rw [h0,sub_self,norm_zero,add_comm]
      exact sqrt_le_sqrt (add_le_add (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖z.fst-0‖]) A.hx.le) le_rfl)
    · intro u
      apply hp (W u) _ (fun _ _ ↦ rfl) ⟨rfl,smooth_section (w:=D.w u) (D.smooth u)⟩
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
  obtain ⟨u,hu'⟩ := hc
  exact ⟨W u,fun _ _ ↦ rfl,⟨rfl,smooth_section (w:=D.w u) (D.smooth u)⟩,hu'⟩


theorem AxisHistory.forget {α : ℝ} {a : ∀ {d : ℕ}, Instance (V d) (V d) A → Access d}
    {f g : ∀ {d : ℕ}, Instance (V d) (V d) A → Prop}
    (h : AxisHistory A α ε a (fun w ↦ f w ∧ g w)) : AxisHistory A α ε a f := by
  obtain ⟨T,d,hb,hh⟩ := h
  refine ⟨T,d,hb,?_⟩
  intro Ω _ σ _ P N hp
  obtain ⟨w,hw,hf,hh'⟩ := hh Ω σ P N (fun w r hz hs ↦ hp w r hz hs.1)
  exact ⟨w,hw,hf.1,hh'⟩

theorem history_f (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) :
    AxisHistory A (A.Lf/A.μx) ε fInfo (fun w ↦ w.g = quad A.μy) :=
  AxisHistory.forget (g:=fun w ↦ InfDiff w.f) (smooth_f A he hu)

theorem history_g (A : Params) (he : 0 < ε) (hu : ε ≤ 1/2) :
    AxisHistory A (A.Lg/A.μy) ε gInfo (fun w ↦ w.f = quad A.μx) :=
  AxisHistory.forget (g:=fun w ↦ InfDiff w.g) (smooth_g A he hu)
end Sample
end Saddle.Hard
