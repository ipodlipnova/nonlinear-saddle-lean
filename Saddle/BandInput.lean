import Saddle.BandSection
noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {B : Oracle.Shape}
open Saddle.Hard.Sample.Frame Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
variable {H : Band m} {w : Full (V m) (V m) B}

theorem layer_zero (A : Coeff m) : layerMap A 0 = 0 := by
  ext i
  simp [layerMap]

theorem Layered.xs (h : Layered w H) (v : V m) :
    LinearSlope (fun x ↦ w.gx x v) H.xx := by
  intro x a t
  dsimp only
  rw [h.x,h.x,layer_affine]
  abel

theorem Layered.ys (h : Layered w H) (u : V m) : LinearSlope (w.gy u) H.yy := by
  intro y b t
  rw [h.y,h.y,layer_affine]
  abel

/-- Equality of the two increments around a rectangle forces signed skew symmetry. -/
theorem Layered.cross (h : Layered w H) : SkewPair (layerMap H.xy) (layerMap H.yx) := by
  intro v u
  have hx (b : V m) := affine_increment (w.grad_x b) (h.xs b) 0 u
  have hy (a : V m) := affine_increment (w.grad_y a) (h.ys a) 0 v
  have h₁ := hx v
  have h₂ := hx 0
  have h₃ := hy u
  have h₄ := hy 0
  simp only [zero_add,h.x,h.y,layer_zero,inner_add_left,inner_zero_left] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

theorem Layered.controls (h : Layered w H) : BandClass B H := by
  obtain ⟨sx,dx⟩ := affine_class (w.grad_x 0) (h.xs 0) (w.modelX 0)
  obtain ⟨sy,dy⟩ := affine_class (w.grad_y 0) (h.ys 0) (w.modelY 0)
  refine ⟨sx,sy,h.cross,dx,dy,?_,?_⟩
  · intro a
    simpa [h.x,layer_zero] using w.lip_x 0 a 0 0
  · intro a
    simpa [h.y,layer_zero] using w.lip_y a 0 0 0

theorem Layered.center (h : Layered w H) {p : Pt m} (hs : SaddleAt w.F p) :
    Center H p.fst p.snd := by
  have hx : IsLocalMin (fun u ↦ w.F u p.snd) p.fst :=
    Filter.Eventually.of_forall fun u ↦ (hs u p.snd).2
  have hy : IsLocalMin (fun v ↦ -w.F p.fst v) p.snd :=
    Filter.Eventually.of_forall fun v ↦ neg_le_neg (hs p.fst v).1
  have he := hx.hasFDerivAt_eq_zero (w.grad_x p.snd p.fst).hasFDerivAt
  have hf := hy.hasFDerivAt_eq_zero (w.grad_y p.fst p.snd).hasFDerivAt
  rw [map_eq_zero_iff _ (InnerProductSpace.toDual ℝ _).injective,h.x] at he
  rw [map_eq_zero_iff _ (InnerProductSpace.toDual ℝ _).injective,h.y] at hf
  exact ⟨fun i ↦ congrArg (fun v : V m ↦ v i) he,fun i ↦ congrArg (fun v : V m ↦ v i) hf⟩

end Saddle.Hard.Rotation
