import Saddle.TraceLimits
noncomputable section
namespace Saddle.Oracle.Trace.Finite
open Saddle.Energy Real MeasureTheory Saddle.Budgets Saddle.Hard.Sample
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- At a = b = 1 and c = 0, the oracle at zero determines the saddle exactly.
The procedure has the same measurability guarantee as in the main theorem. -/
theorem one_call (B : Shape) (hx : B.Lx = B.μx) (hy : B.Ly = B.μy) (hc : B.Lxy = 0) :
    ∃ p : Plan (Pair X Y) (Pair X Y), Implements p ∧ ∀ w : Full X Y B,
      p.total w.reply = 1 ∧ SaddleAt w.F (p.run (fun _ ↦ w.reply)) := by
  let r := fun z : Pair X Y ↦ pair (-(B.μx⁻¹ • z.fst)) (-(B.μy⁻¹ • z.snd))
  let p := Plan.ask 2 (0 : Pair X Y) (fun z ↦ Plan.done (r z))
  have hr : Regular (fun _ : Unit ↦ p) :=
    .ask 2 (fun _ ↦ 0) (fun a ↦ .done (r a.2)) continuous_const
      (.done _ (by unfold r pair; fun_prop))
  refine ⟨p,implements hr,?_⟩
  intro w
  refine ⟨rfl,?_⟩
  let x := -(B.μx⁻¹ • w.gx 0 0)
  let y := -(B.μy⁻¹ • w.gy 0 0)
  have ex := w.separate.lip_x x y 0 0
  have ey := w.separate.lip_y x y 0 0
  change ‖(w.gx x y - B.μx • x) - (w.gx 0 0 - B.μx • (0:X))‖ ≤ _ at ex
  change ‖(w.gy x y - B.μy • y) - (w.gy 0 0 - B.μy • (0:Y))‖ ≤ _ at ey
  have dx : B.μx • x = -w.gx 0 0 := by simp [x,smul_smul,B.hx.ne']
  have dy : B.μy • y = -w.gy 0 0 := by simp [y,smul_smul,B.hy.ne']
  simp [Shape.params,hx,hy,hc,dx] at ex
  simp [Shape.params,hx,hy,hc,dy] at ey
  intro u v
  have hu := (w.modelX y x u).1
  have hv := (w.modelY x y v).1
  dsimp only at hu hv
  rw [ex,inner_zero_left,add_zero] at hu
  rw [ey,inner_zero_left,add_zero] at hv
  change w.F x v ≤ w.F x y ∧ w.F x y ≤ w.F u y
  have h1 := B.hx
  have h2 := B.hy
  exact ⟨neg_le_neg_iff.mp ((le_add_of_nonneg_right (by positivity)).trans hv),
    (le_add_of_nonneg_right (by positivity)).trans hu⟩

end Saddle.Oracle.Trace.Finite
