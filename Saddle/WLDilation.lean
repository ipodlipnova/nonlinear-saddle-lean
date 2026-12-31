import Saddle.WLBase

/-! Isotropic changes of length preserve the class and the value-and-gradient oracle. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Resisting Saddle.Oracle Saddle.Simulation
open scoped ENNReal RealInnerProductSpace
variable {d T : ℕ} {B : Shape} {s r ε : ℝ}

namespace Dilation

theorem grad {f : V d → ℝ} {x v : V d} (hs : 0 < s)
    (hf : HasGradientAt f v (s⁻¹ • x)) :
    HasGradientAt (fun z ↦ s^2 * f (s⁻¹ • z)) (s • v) x := by
  let A := s⁻¹ • ContinuousLinearMap.id ℝ (V d)
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  convert! (hf.comp x A.hasFDerivAt).const_mul (s^2) using 1
  ext u
  change ⟪s • v, u⟫ = s^2 * ⟪v, s⁻¹ • u⟫
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem strong {f : V d → ℝ} {μ : ℝ} (hs : 0 < s)
    (hf : StrongConvexOn Set.univ μ f) :
    StrongConvexOn Set.univ μ (fun z ↦ s^2 * f (s⁻¹ • z)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb h
  have H := mul_le_mul_of_nonneg_left
    (hf.2 (Set.mem_univ (s⁻¹ • x)) (Set.mem_univ (s⁻¹ • y)) ha hb h) (sq_nonneg s)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)] at H
  dsimp only
  rw [smul_add, smul_comm s⁻¹ a x, smul_comm s⁻¹ b y]
  refine H.trans_eq ?_
  simp only [smul_eq_mul]
  field_simp

theorem lip {a b : ℝ} {f : V d → V d → V d} (hs : 0 < s)
    (hf : ∀ x y u v, ‖f x y - f u v‖ ≤ a * ‖x-u‖ + b * ‖y-v‖)
    (x y u v : V d) :
    ‖s • f (s⁻¹ • x) (s⁻¹ • y) - s • f (s⁻¹ • u) (s⁻¹ • v)‖ ≤
      a * ‖x-u‖ + b * ‖y-v‖ := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  apply (mul_le_mul_of_nonneg_left (hf _ _ _ _) hs.le).trans_eq
  simp only [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  field_simp

/-- Dilation of a task with unchanged strong convexity and block Lipschitz bounds. -/
def task (hs : 0 < s) (w : Full (V d) (V d) B) : Full (V d) (V d) B where
  F x y := s^2 * w.F (s⁻¹ • x) (s⁻¹ • y)
  gx x y := s • w.gx (s⁻¹ • x) (s⁻¹ • y)
  gy x y := s • w.gy (s⁻¹ • x) (s⁻¹ • y)
  grad_x y x := grad hs (w.grad_x _ _)
  grad_y x y := by simpa only [mul_neg] using grad (x := y) hs (w.grad_y (s⁻¹ • x) _)
  sc_x y := strong hs (w.sc_x _)
  sc_y x := by simpa only [mul_neg] using strong hs (w.sc_y (s⁻¹ • x))
  lip_x := lip hs w.lip_x
  lip_y := lip hs w.lip_y

theorem smooth (hs : 0 < s) {w : Full (V d) (V d) B} (hw : SmoothPayoff w.F) :
    SmoothPayoff (task hs w).F := by
  exact contDiff_const.mul (hw.comp ((contDiff_fst.const_smul s⁻¹).prodMk
    (contDiff_snd.const_smul s⁻¹)))

theorem saddle (hs : 0 < s) {w : Full (V d) (V d) B} {z : Pt d} (hz : SaddleAt w.F z) :
    SaddleAt (task hs w).F (s • z) := by
  intro x y
  obtain ⟨h1,h2⟩ := hz (s⁻¹ • x) (s⁻¹ • y)
  change s^2 * w.F (s⁻¹ • s • z.fst) (s⁻¹ • y) ≤
      s^2 * w.F (s⁻¹ • s • z.fst) (s⁻¹ • s • z.snd) ∧
    s^2 * w.F (s⁻¹ • s • z.fst) (s⁻¹ • s • z.snd) ≤
      s^2 * w.F (s⁻¹ • x) (s⁻¹ • s • z.snd)
  simp only [inv_smul_smul₀ hs.ne']
  exact ⟨mul_le_mul_of_nonneg_left h1 (sq_nonneg s), mul_le_mul_of_nonneg_left h2 (sq_nonneg s)⟩


local instance WLDilationMS (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance WLDilationBS (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

/-- Map a record into the coordinates of the dilated problem. -/
def entry (s : ℝ) (z : Pt d × ℝ × Pt d) : Pt d × ℝ × Pt d :=
  (s • z.1,s^2*z.2.1,s • z.2.2)

def run (s : ℝ) (p : Rules d) : Rules d where
  ask l := s⁻¹ • p.ask (l.map (entry s))
  halt l := p.halt (l.map (entry s))
  out l := s⁻¹ • p.out (l.map (entry s))

theorem legal (s : ℝ) {p : Rules d} (hp : JointRules (fun _ : Unit ↦ p)) :
    JointRules (fun _ : Unit ↦ run s p) := by
  intro Y _ a l ha hl
  have hm : Records (fun y ↦ (l y).map (entry s)) := by
    induction hl with
    | empty => exact Records.empty
    | cons h _ ih =>
      have hc : Continuous (entry (d := d) s) := by unfold entry; fun_prop
      exact Records.cons (hc.measurable.comp h) ih
  obtain ⟨h1,h2,h3⟩ := hp Y a _ ha hm
  exact ⟨h1.const_smul s⁻¹,h2,h3.const_smul s⁻¹⟩

theorem respond (hs : 0 < s) (w : Full (V d) (V d) B) (z : Pt d) :
    entry s (s⁻¹ • z,fullInfo w (s⁻¹ • z)) = (z,fullInfo (task hs w) z) := by
  unfold entry
  rw [smul_inv_smul₀ hs.ne']
  rfl

theorem books (hs : 0 < s) (p : Rules d) (w : Full (V d) (V d) B) (n : ℕ) :
    ((run s p).logbook (fullInfo w) n).map (entry s) = p.logbook (fullInfo (task hs w)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Rules.logbook, List.map_cons, Rules.logbook]
    simp only [run] at ih ⊢
    rw [ih,respond hs]

theorem predicted (s : ℝ) (p : Rules d) (l : History (V d)) (t : ℕ) :
    (run s p).predict t l = s⁻¹ • p.predict t (l.map (entry s)) := by
  classical
  unfold Rules.predict
  simp only [run,List.map_drop]
  split <;> simp

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- The dilation is chosen once for the whole family, before sampling an instance. -/
def resize [IsProbabilityMeasure μ] (hs : 0 < s) (D : RadiusLaw d T B ε r μ) : RadiusLaw d T B ε (s*r) μ where
  task x := task hs (D.task x)
  center x := s • D.center x
  saddle x := saddle hs (D.saddle x)
  smooth x := smooth hs (D.smooth x)
  radius x := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,D.radius]
  obs := by
    have hh := D.obs.comp (measurable_fst.prodMk (measurable_snd.const_smul s⁻¹) :
      Measurable (fun z : X × Pt d ↦ (z.1,s⁻¹ • z.2)))
    exact (measurable_const.mul hh.fst).prodMk (hh.snd.const_smul s)
  point := D.point.const_smul s
  bad p hp := by
    apply (D.bad _ (legal s hp)).trans
    refine measureReal_mono ?_
    intro x h
    simp only [Set.mem_ofPred_eq,predicted,books hs] at h ⊢
    have hh := mul_lt_mul_of_pos_left h hs
    have hnorm (z : Pt d) : s * ‖z‖ = ‖s • z‖ := by
      rw [norm_smul,Real.norm_of_nonneg hs.le]
    rw [hnorm,smul_sub,smul_inv_smul₀ hs.ne'] at hh
    exact lt_of_eq_of_lt (by ring) hh

end Dilation
end Saddle.Hard.Sample
