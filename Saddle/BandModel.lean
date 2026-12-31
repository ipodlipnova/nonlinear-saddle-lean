import Saddle.BandCopies
noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {B : Oracle.Shape}
open Saddle.Hard.Sample.Frame Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
variable {e : V n} {H : Band m}

def bx (H : Band m) (e : V n) (x : GroupR m n) := H.bx • edge e x
def byVec (H : Band m) (e : V n) (x : GroupR m n) := H.by' • edge e x
def gxB (H : Band m) (e : V n) (x : GroupR m n) (u v : V (m*n)) :=
  linearPart H.xx x u + linearPart H.xy x v + bx H e x
def gyB (H : Band m) (e : V n) (x : GroupR m n) (u v : V (m*n)) :=
  linearPart H.yx x u + linearPart H.yy x v + byVec H e x
def objectiveB (H : Band m) (e : V n) (x : GroupR m n) (u v : V (m*n)) :=
  H.constant + (⟪gxB H e x u v + bx H e x,u⟫ - ⟪gyB H e x u v + byVec H e x,v⟫)/2

variable (h : BandClass B H) (e : V n) (x : GroupR m n)

include h in
theorem mxBand (v : V (m*n)) : Models (fun u ↦ objectiveB H e x u v)
    (fun u ↦ gxB H e x u v) B.μx B.Lx := by
  intro u w
  have he : objectiveB H e x w v - objectiveB H e x u v - ⟪gxB H e x u v,w-u⟫ =
      ⟪linearPart H.xx x (w-u),w-u⟫/2 := by
    simp only [objectiveB,gxB,gyB,lin_sub,inner_sub_right,inner_sub_left,inner_add_left]
    linarith only [lift_adj h.sx x w u,lift_skew h.mixed x v u,lift_skew h.mixed x v w]
  obtain ⟨hl,hu⟩ := lift_bounds h.dx x (w-u)
  constructor <;> linarith only [hl,hu,he]

include h in
theorem myBand (u : V (m*n)) : Models (fun v ↦ -objectiveB H e x u v)
    (gyB H e x u) B.μy B.Ly := by
  intro v w
  have he : -objectiveB H e x u w - -objectiveB H e x u v - ⟪gyB H e x u v,w-v⟫ =
      ⟪linearPart H.yy x (w-v),w-v⟫/2 := by
    simp only [objectiveB,gxB,gyB,lin_sub,inner_sub_right,inner_sub_left,inner_add_left]
    linarith only [lift_adj h.sy x w v,lift_skew h.mixed x v u,lift_skew h.mixed x w u]
  obtain ⟨hl,hu⟩ := lift_bounds h.dy x (w-v)
  constructor <;> linarith only [hl,hu,he]
open Asymptotics in
theorem model_grad {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g : E → E} {μ L : ℝ} (hm : 0 ≤ μ) (hf : Models f g μ L) (u : E) :
    HasGradientAt f (g u) u := by
  rw [hasGradientAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsmall : (fun a : E ↦ ‖a‖^2) =o[𝓝 0] fun a ↦ a :=
    ((isLittleO_pow_id (𝕜 := ℝ) (by decide : 1 < 2)).comp_tendsto
      (show Tendsto (fun a : E ↦ ‖a‖) (𝓝 0) (𝓝 0) by
        simpa using (continuous_norm.tendsto (0 : E)))).of_norm_right
  apply IsBigO.trans_isLittleO _ hsmall
  apply isBigO_of_le' (c := L/2)
  intro a
  change ‖f (u+a) - f u - ⟪g u,a⟫‖ ≤ _
  obtain ⟨hl,hu⟩ := hf u (u+a)
  rw [add_sub_cancel_left] at hl hu
  have hn : 0 ≤ f (u+a)-f u-⟪g u,a⟫ := by
    linarith only [hl,mul_nonneg (show 0 ≤ μ/2 by positivity) (sq_nonneg ‖a‖)]
  rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg (sq_nonneg _)]
  linarith only [hu]

def bandTask (h : BandClass B H) (e : V n) (x : GroupR m n) : Full (V (m*n)) (V (m*n)) B where
  F := objectiveB H e x
  gx := gxB H e x
  gy := gyB H e x
  grad_x v := model_grad B.hx.le (mxBand h e x v)
  grad_y u := model_grad B.hy.le (myBand h e x u)
  sc_x v := models_strong (mxBand h e x v)
  sc_y u := models_strong (myBand h e x u)
  lip_x u v w z := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (gxB H e x w v) _).trans
    apply add_le_add (models_lip (mxBand h e x v) B.hx.le (B.hx.le.trans B.hLx) u w)
    simp only [gxB,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← lin_sub]
    exact lift_cross B.hxy h.xy x (v-z)
  lip_y u v w z := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (gyB H e x w v) _).trans
    apply add_le_add _ (models_lip (myBand h e x w) B.hy.le (B.hy.le.trans B.hLy) v z)
    simp only [gyB,add_sub_add_right_eq_sub,← lin_sub]
    exact lift_cross B.hxy h.yx x (u-w)

theorem task_info (h : BandClass B H) (e : V n) (x : GroupR m n) :
    fullInfo (bandTask h e x) = bandInfo H e x := rfl

end Saddle.Hard.Rotation

