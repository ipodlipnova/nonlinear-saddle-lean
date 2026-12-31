import Saddle.TraceExact
import Saddle.BandModel
noncomputable section
namespace Saddle.Oracle.Trace.Finite
open Saddle.Energy Real MeasureTheory Saddle.Budgets Saddle.Hard.Sample
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
open Saddle.Normalization Saddle.Hard.Rotation Saddle.Hard.Axis
open scoped RealInnerProductSpace
variable {A : Params}

omit [CompleteSpace X] in
theorem add_model {f : X → ℝ} {g : X → X} {L : ℝ} (hf : Models f g 0 L) (μ b : ℝ) :
    Models (fun x ↦ quad μ x + f x - b) (fun x ↦ μ • x + g x) μ (μ+L) := by
  intro u v
  obtain ⟨hl,hu⟩ := hf u v
  have he : quad μ v = quad μ u + ⟪μ • u, v-u⟫ + μ/2*‖v-u‖^2 := by
    unfold quad
    rw [real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,
      norm_sub_rev v u,norm_sub_sq_real]
    ring
  dsimp only
  rw [inner_add_left]
  constructor <;> linarith only [he,hl,hu]

def addBack (w : Instance X Y A) : Full X Y (combined A) := by
  let F := fun x y ↦ quad A.μx x + w.G x y - quad A.μy y
  let g := fun x y ↦ A.μx • x + w.gx x y
  let h := fun x y ↦ A.μy • y + w.gy x y
  have hx (y : Y) : Models (fun x ↦ F x y) (fun x ↦ g x y) A.μx (A.μx + A.Lxx) :=
    add_model (w.modelX y) _ _
  have hy (x : X) : Models (fun y ↦ -F x y) (h x) A.μy (A.μy + A.Lyy) := by
    rw [show (fun y ↦ -F x y) = (fun y ↦ quad A.μy y + -w.G x y - quad A.μx x)
      by funext y; unfold F; ring]
    exact add_model (w.modelY x) _ _
  refine ⟨F,g,h,fun y ↦ model_grad A.hx.le (hx y),fun x ↦ model_grad A.hy.le (hy x),
    fun y ↦ Saddle.Hard.models_strong (hx y),fun x ↦ Saddle.Hard.models_strong (hy x),?_,?_⟩
  · intro x y u v
    unfold g
    rw [add_sub_add_comm]
    apply (norm_add_le _ _).trans
    apply (add_le_add (quad_lip A.hx.le x u) (w.lip_x x y u v)).trans_eq
    simp only [combined]
    ring
  · intro x y u v
    unfold h
    rw [add_sub_add_comm]
    apply (norm_add_le _ _).trans
    apply (add_le_add (quad_lip A.hy.le y v) (w.lip_y x y u v)).trans_eq
    simp only [combined]
    ring

theorem same_coupling (w : Instance X Y A) :
    (addBack w).separate.G = w.G ∧ (addBack w).separate.gx = w.gx ∧
    (addBack w).separate.gy = w.gy := by
  refine ⟨?_,?_,?_⟩ <;> funext x y
  · change quad A.μx x + w.G x y - quad A.μy y - quad A.μx x + quad A.μy y = _
    ring
  · exact add_sub_cancel_left _ _
  · exact add_sub_cancel_left _ _

theorem same_full (B : Shape) (w : Full X Y B) :
    (addBack w.separate).F = w.F ∧ (addBack w.separate).reply = w.reply := by
  refine ⟨w.same_objective,?_⟩
  funext z
  change pair (B.μx • z.fst + (w.gx z.fst z.snd - B.μx • z.fst))
    (B.μy • z.snd + (w.gy z.fst z.snd - B.μy • z.snd)) = _
  rw [add_sub_cancel,add_sub_cancel]
  rfl

end Saddle.Oracle.Trace.Finite
