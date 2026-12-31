import Saddle.ObjectivePrice
import Saddle.WLDilation
import Saddle.MassBound

/-! The diagonal hard families at a prescribed, common weighted starting radius.
The homothety acts on the entire adaptive value-and-gradient transcript. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Normalization
variable {d m T : ℕ} {B : Shape} {R s ε : ℝ}

theorem scale_distance (A : Params) (hs : 0 < s) (x y : Pt d) :
    distance A (s • x) (s • y) = s * distance A x y := by
  have h (z : Pt d) : toScaled A (s • z) = s • toScaled A z := by
    apply same_pair
    · exact smul_comm _ _ z.fst
    · exact smul_comm _ _ z.snd
  rw [← distance_scaled, ← distance_scaled, h, h, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]

theorem scale_start (A : Params) (hs : 0 < s) (z : Pt d) :
    distance A 0 (s • z) = s * distance A 0 z := by
  simpa only [smul_zero] using scale_distance A hs 0 z

/-- Dilation of a full distribution, including possibly nonmeasurable deterministic
decision functions. The scale is common to the entire distribution. -/
def Distribution.dilate (D : Distribution d T B ε) (hs : 0 < s) : Distribution d T B ε where
  w u := Dilation.task hs (D.w u)
  r u := s • D.r u
  saddle u := saddle_strict (w := Dilation.task hs (D.w u))
    (Dilation.saddle hs (D.saddle u).unique.1)
  smooth u := Dilation.smooth hs (D.smooth u)
  pos u := by rw [scale_start _ hs]; exact mul_pos hs (D.pos u)
  failure ask out := by
    let conv : Pt d → Pt d := fun z ↦ s⁻¹ • z
    let new : Recode d := fun _ f v ↦ (s^2*f,s • v)
    have ht (u) := redo_exact conv new (D.w u) (Dilation.task hs (D.w u))
      (fun z ↦ rfl) ask T
    apply (D.failure (conv ∘ ask ∘ redo new ask) (conv ∘ out ∘ redo new ask)).trans
    refine measureReal_mono ?_
    intro u h
    simp only [Set.mem_ofPred_eq,Function.comp_apply,ht] at h ⊢
    have hh := mul_lt_mul_of_pos_left h hs
    rw [← scale_distance _ hs] at hh
    unfold conv at hh
    rw [smul_inv_smul₀ hs.ne'] at hh
    rw [scale_start _ hs]
    exact lt_of_eq_of_lt (by ring) hh

/-- The diagonal chain before changing its scale. -/
theorem radius_x (B : Shape) (hx : 4 ≤ B.Lx/B.μx) (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ (T d : ℕ) (D : Distribution d T B ε),
      (∀ u, (D.r u).snd = 0) ∧ (∃ r, 0 < r ∧ ∀ u, distance B.params 0 (D.r u) = r) ∧
      √(B.Lx/B.μx)*log (1/ε) ≤ 256*((T:ℝ)+1) := by
  let a := B.Lx/B.μx/3
  have ha : 4/3 ≤ a := by unfold a;linarith
  obtain ⟨d,D,hp⟩ := diagonal_family (show 1 < a by linarith) he hu
  have h1 : 3*a ≤ (broad B).Lx/(broad B).μx := by change 3*a ≤ B.Lx/B.μx;unfold a;linarith
  have h2 : (3:ℝ)*1 ≤ (broad B).Ly/(broad B).μy := by
    change 3*1 ≤ 3*B.μy/B.μy
    rw [mul_div_cancel_right₀ _ B.hy.ne',mul_one]
  have h3 : (3:ℝ)*1 ≤ (broad B).Lxy/√((broad B).μx*(broad B).μy) := by
    have hn := (sqrt_pos.mpr (mul_pos B.hx B.hy)).ne'
    change 3*1 ≤ 3*√(B.μx*B.μy)/√(B.μx*B.μy)
    rw [mul_div_cancel_right₀ _ hn,mul_one]
  let Z := D.transport h1 h2 h3 (by norm_num)
  have hz (u) : (Z.r u).snd = 0 := by
    change unscale B.μy (writePart u.2 D.p.snd) = 0
    rw [hp,show writePart u.2 (0 : V _) = 0 by apply PiLp.ext;intro i;simp [writePart]]
    simp [unscale]
  have hr (u) : distance B.params 0 (Z.r u) = ‖D.p‖ := by
    change distance (broad B).params 0
      (fromScaled (broad B).params (rotate (identityBases d) (plant u D.p))) = ‖D.p‖
    rw [← distance_scaled,round_trip,
      show toScaled (broad B).params (0 : Pt d) = 0 from by apply same_pair <;> simp [toScaled,pair],
      zero_sub,norm_neg,LinearIsometryEquiv.norm_map,plant_norm D.dim]
  refine ⟨_,d,Z.isolate (B:=B) rfl rfl rfl hz,hz,⟨_,D.pos,hr⟩,?_⟩
  have hi : √(B.Lx/B.μx) ≤ 2*√a := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (by linarith : 0 ≤ a)]
    exact ⟨by positivity,by unfold a;linarith⟩
  linarith only [longer_log ha he hu,mul_le_mul_of_nonneg_right hi
    (by linarith [log_half he hu] : 0 ≤ log (1/ε))]
theorem radius_zero (B : Shape) (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ (d : ℕ) (D : Distribution d 0 B ε), (∀ u, (D.r u).snd = 0) ∧
      ∃ r, 0 < r ∧ ∀ u, distance B.params 0 (D.r u) = r := by
  let B' : Shape := ⟨B.μx,B.μy,4*B.μx,B.Ly,B.Lxy,B.hx,B.hy,
    by linarith [B.hx],B.hLy,B.hxy⟩
  have hx : 4 ≤ B'.Lx/B'.μx := (le_div_iff₀ B.hx).mpr le_rfl
  obtain ⟨t,d,D,hs,hradius,_⟩ := radius_x B' hx he hu
  have hr (u) : StrictAt B.params (translated B (D.r u).fst).F (D.r u) := by
    intro x y
    change quad B.μx ((D.r u).fst-(D.r u).fst) - quad B.μy y +
        B.μy/2*‖y-(D.r u).snd‖^2 ≤
        quad B.μx ((D.r u).fst-(D.r u).fst)-quad B.μy (D.r u).snd ∧
        quad B.μx ((D.r u).fst-(D.r u).fst)-quad B.μy (D.r u).snd +
        B.μx/2*‖x-(D.r u).fst‖^2 ≤ quad B.μx (x-(D.r u).fst)-quad B.μy (D.r u).snd
    simp [hs,quad]
  have hfail : ∀ ask out : History (V d) → Pt d,
      99/100 ≤ (law d).real {u | 11/10*(ε*distance B.params 0 (D.r u)) <
        distance B.params (out (observations (translated B (D.r u).fst) ask 0)) (D.r u)} :=
    fun _ out ↦ D.failure (fun _ ↦ 0) (fun _ ↦ out [])
  exact ⟨d,⟨fun u ↦ translated B (D.r u).fst,D.r,hr,
    fun _ ↦ (contDiff_const.mul ((contDiff_fst.sub contDiff_const).norm_sq (𝕜:=ℝ))).sub
      (contDiff_const.mul (contDiff_snd.norm_sq (𝕜:=ℝ))),D.pos,hfail⟩,hs,hradius⟩

theorem radius_first_unscaled (B : Shape) (he : 0 < ε) (hu : ε ≤ 1/2) :
    ∃ (T d : ℕ) (D : Distribution d T B ε), (∀ u, (D.r u).snd = 0) ∧
      (∃ r, 0 < r ∧ ∀ u, distance B.params 0 (D.r u) = r) ∧
      √(B.Lx/B.μx) * (if 4 ≤ B.Lx/B.μx then 2*log (1/ε) else 1) ≤ 512*((T:ℝ)+1) := by
  split
  next h =>
    obtain ⟨T,d,D,hz,hr,hh⟩ := radius_x B h he hu
    exact ⟨T,d,D,hz,hr,by linarith⟩
  next h =>
    obtain ⟨d,D,hz,hr⟩ := radius_zero B he hu
    refine ⟨0,d,D,hz,hr,?_⟩
    rw [mul_one]
    apply sqrt_le_iff.mpr;norm_num;linarith

theorem radius_first (B : Shape) (he : 0 < ε) (hu : ε ≤ 1/2) (hR : 0 < R) :
    ∃ (T d : ℕ) (D : Distribution d T B ε), (∀ u, (D.r u).snd = 0) ∧
      (∀ u, distance B.params 0 (D.r u) = R) ∧
      √(B.Lx/B.μx) * (if 4 ≤ B.Lx/B.μx then 2*log (1/ε) else 1) ≤ 512*((T:ℝ)+1) := by
  obtain ⟨T,d,D,hz,⟨r,hr,hr'⟩,hb⟩ := radius_first_unscaled B he hu
  have hs := div_pos hR hr
  refine ⟨T,d,D.dilate hs,?_,?_,hb⟩
  · intro u
    change (R / r) • (D.r u).snd = 0
    rw [hz,smul_zero]
  · intro u
    change distance B.params 0 ((R/r) • D.r u) = R
    rw [scale_start _ hs,hr',div_mul_cancel₀ _ hr.ne']

end Saddle.Hard.Sample
