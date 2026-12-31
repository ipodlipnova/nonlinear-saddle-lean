import Saddle.RadiusObjectivePrice
import Saddle.HolderOriginal
import Saddle.VarianceActual

/-! # Squared accuracy in Table 4 and the deterministic subclasses -/
noncomputable section
namespace Saddle.Hard.Sample.Multi
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace Saddle.Stochastic Saddle.Normalization
open scoped ENNReal RealInnerProductSpace

theorem unit_distance {A : Params} (hx : A.μx = 1) (hy : A.μy = 1) {d : ℕ} (u z : Pt d) :
    distance A u z = ‖u-z‖ := by
  rw [distance,hx,hy,one_mul,one_mul,WithLp.prod_norm_eq_of_L2]
  rfl

theorem squared_G :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Params), A.μx = 1 → A.μy = 1 →
    ∀ (Γ ε : ℝ), 0 < ε → ε ≤ Γ/4 →
    SquaredPrice A 2 Γ ε (Budgets.target A.Lxx A.Lyy A.Lxy * stageWeight A Γ ε / C)
      (fun w ↦ w.f = quad A.μx ∧ w.g = quad A.μy ∧ SmoothPayoff w.G) := by
  obtain ⟨C,hC,h⟩ := table_G
  refine ⟨C,hC,?_⟩
  intro A hx hy Γ ε he hu
  have hr : 0 < Γ := by linarith
  obtain ⟨d,h⟩ := h A hx hy Γ ε he hu
  refine ⟨d,?_⟩
  intro Ω _ σ _ P hp
  have heq (r : Pt d) (hr' : ‖r‖ = √Γ) : distance A 0 r ^ 2 = Γ := by
    rw [unit_distance hx hy,zero_sub,norm_neg,hr',Real.sq_sqrt hr.le]
  obtain ⟨w,r,hf,hg,hsm,hs,hr',hc⟩ := h Ω σ P (by
    intro w r hf hg hsm hs hρ
    obtain ⟨ht,ha⟩ := hp w r ⟨hf,hg,hsm⟩ hs (heq r hρ)
    refine ⟨ht,.inr (.inr ?_)⟩
    rw [Real.sq_sqrt he.le]
    simpa only [unit_distance hx hy] using ha)
  exact ⟨w,r,⟨hf,hg,hsm⟩,hs,heq r hr',hc⟩

/-- Subtracting the known quadratic gives exactly the smoothness used in the
lower-bound row. A vector query needs only the indicated affine correction. -/
theorem remainder_data {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {f : X → ℝ} {a : X → X} {m L : ℝ} (h : Models f a m L) (hl : m ≤ L) :
    Holder.Data (fun z ↦ f z - quad m z) (fun z ↦ a z - m • z) 1 (L-m) := by
  refine ⟨?_,?_,zero_le_one,le_rfl,sub_nonneg.mpr hl⟩
  · intro x y
    have he : quad m y = quad m x + ⟪m • x, y-x⟫ + m/2*‖y-x‖^2 := by
      unfold quad
      rw [real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,
        norm_sub_rev y x,norm_sub_sq_real]
      ring
    simp only [inner_sub_left]
    linarith only [he,(h x y).1]
  · intro x y _
    rw [Real.rpow_one]
    exact remove_lip h hl x y

theorem remainder_pair {d : ℕ} {A : Params} (w : Instance (V d) (V d) A) :
    Holder.Data (fun x ↦ w.f x - quad A.μx x) (fun x ↦ w.df x - A.μx • x) 1 (A.Lf-A.μx) ∧
    Holder.Data (fun y ↦ w.g y - quad A.μy y) (fun y ↦ w.dg y - A.μy • y) 1 (A.Lg-A.μy) :=
  ⟨remainder_data (first_order w.grad_f w.sc_f w.lip_f) A.hf,
    remainder_data (first_order w.grad_g w.sc_g w.lip_g) A.hg⟩

/-- Each column is a worst case over inputs. The two witnesses may differ. -/
theorem objective_budget {D V : ℝ} {B : ℝ≥0∞}
    (hd : ENNReal.ofReal (D / 49152) ≤ B) (hv : ENNReal.ofReal (V / 8) ≤ B) :
    ENNReal.ofReal ((D+V) / 98304) ≤ B := by
  rcases le_total V D with h|h
  · exact (ENNReal.ofReal_le_ofReal (by linarith : (D+V) / 98304 ≤ D / 49152)).trans hd
  rcases le_total V 0 with h'|h'
  · rw [ENNReal.ofReal_of_nonpos (by linarith : (D+V)/98304 ≤ 0)]
    exact bot_le
  exact (ENNReal.ofReal_le_ofReal (by linarith : (D+V) / 98304 ≤ V / 8)).trans hv

end Saddle.Hard.Sample.Multi
