import Saddle.FieldsCut

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

structure ValidFamily (d m T : ℕ) (a b c ε : ℝ) where
  J : World d → Pt d → ℝ
  p : Pt (m+1)
  pos : 0 < ‖p‖
  sm : ∀ u, CurvatureOK a b c (J u)
  center_ok : ∀ u, localSaddle (J u) (plant u p)
  dim : m+1 ≤ d
  hard : ∀ ask out : History (V d) → Pt d, 99/100 ≤ (law d).real
    {u | 11/10*(ε*‖p‖) <
      errorOf T (fun v ↦ answer (J v)) (fun v ↦ plant v p) ask out u}

theorem built (D : Design) {θ ψ : ℝ} (hθ : 1 ≤ θ) (hψ : 1 ≤ ψ)
    (hs : 1 ≤ D.n*θ/ψ) (ht : 1 ≤ D.n*ψ/θ)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hN : D.N = blocks D.n ε) :
    let T := Chain.budget D.n ε D.r
    D.n * D.r * log (1/ε) / 8 < (T : ℝ)+1 ∧
    ∃ d : ℕ, Nonempty (ValidFamily d D.size T (3*D.diag θ ψ) (3*D.diag ψ θ) (3*D.mix) ε) := by
  intro T
  have hmix : 1 ≤ D.mix := by
    unfold Design.mix
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) D.hc.one) (by linarith [D.hn])
  have hg := D.good hθ hψ hs ht
  have hflat := flat_of_support hg (fun _ x y hx hy ↦
    ⟨D.support θ ψ x y hx hy,D.support ψ θ y x hy hx⟩)
  obtain ⟨H,hH,hw⟩ := radii hg (D.diag_ge hs) (D.diag_ge ht) hmix hflat (center D)
  obtain ⟨A,hA,hc⟩ := hw _ (small_ok D H).1
  obtain ⟨hb,d,hd,hs',hp⟩ := chain_family D hθ hψ hs ht he he' hN hH hA
  exact ⟨hb,d,⟨⟨localize A H (small D H) (residual (D.F θ ψ)),center D,center_pos D,
    hc d hd,fun u ↦ (hs' u).2,hd,hp⟩⟩⟩

def identityBases (d : ℕ) : Bases (V d) :=
  (LinearIsometryEquiv.refl ℝ (V d),LinearIsometryEquiv.refl ℝ (V d))

theorem zero_at_local {J : Pt d → ℝ} {z : Pt d} (hj : C2 J) (hs : localSaddle J z) :
    op (gx J) (gy J) z = 0 := by
  have hx := hs.1.hasFDerivAt_eq_zero (partial_X hj z.snd z.fst).hasFDerivAt
  have hy := hs.2.hasFDerivAt_eq_zero (partial_Y hj z.fst z.snd).hasFDerivAt
  rw [map_eq_zero_iff _ (InnerProductSpace.toDual ℝ _).injective] at hx hy
  exact same_pair hx hy

theorem as_history (u : World d) (J : World d → Pt d → ℝ)
    (ask : History (V d) → Pt d) (t : ℕ) :
    run (fun _ v ↦ answer (J v)) ask u t =
    history (fn (payoff (J u))) (op (gx (J u)) (gy (J u))) ask (identityBases d) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,history,ih];rfl

open scoped ContDiff in
def SmoothPayoff (F : V d → V d → ℝ) : Prop :=
  ContDiff ℝ ∞ (fun z : V d × V d ↦ F z.1 z.2)

theorem realize_smooth {B : Shape} {J : V d → V d → ℝ} {g h : V d → V d → V d}
    (hj : Good (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy)) J g h) :
    SmoothPayoff (hj.realize (identityBases d)).F := by
  apply contDiff_infty.mpr
  intro l
  exact (hj.sm l).comp ((contDiff_fst.const_smul (√B.μx)).prodMk
    (contDiff_snd.const_smul (√B.μy)))

structure Distribution (d T : ℕ) (B : Shape) (ε : ℝ) where
  w : World d → Full (V d) (V d) B
  r : World d → Pt d
  saddle : ∀ u, StrictAt B.params (w u).F (r u)
  smooth : ∀ u, SmoothPayoff (w u).F
  pos : ∀ u, 0 < distance B.params 0 (r u)
  failure : ∀ ask out : History (V d) → Pt d, 99/100 ≤ (law d).real
    {u | 11/10*(ε*distance B.params 0 (r u)) <
      distance B.params (out (observations (w u) ask T)) (r u)}

variable {B : Shape}
def ValidFamily.transport (D : ValidFamily d m T a b c ε)
    (hx : a ≤ B.Lx/B.μx) (hy : b ≤ B.Ly/B.μy)
    (hz : c ≤ B.Lxy/√(B.μx*B.μy)) (hc : 0 ≤ c) :
    Distribution d T B ε := by
  let R := identityBases d
  have good (u : World d) : Good (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy))
      (payoff (D.J u)) (gx (D.J u)) (gy (D.J u)) :=
    let hg := lift_control (D.sm u) hc
    ⟨hg.sm,hg.x.relax hx hz,hg.y.relax hy hz⟩
  let w := fun u ↦ (good u).realize R
  let r := fun u ↦ fromScaled B.params (rotate R (plant u D.p))
  have hr (u) : distance B.params 0 (r u) = ‖D.p‖ := by
    unfold r
    rw [← distance_scaled,round_trip,
      show toScaled B.params (0 : Pt d) = 0 from by apply same_pair <;> simp [toScaled,pair],
      zero_sub,norm_neg,LinearIsometryEquiv.norm_map,plant_norm D.dim]
  refine ⟨w,r,fun u ↦ good_saddle (good u) R _ (zero_at_local ((D.sm u).sm 2) (D.center_ok u)),
    fun u ↦ realize_smooth (good u),fun u ↦ (hr u).symm ▸ D.pos,?_⟩
  intro ask out
  apply (D.hard (encode B ask) (encode B out)).trans
  refine measureReal_mono ?_
  intro u hu
  change 11/10*(ε*distance B.params 0 (r u)) <
      distance B.params (out (observations (w u) ask T)) (r u)
  rw [hr,← distance_scaled,show toScaled B.params (r u) = _ from round_trip B.params
    (rotate R (plant u D.p)),show observations (w u) ask T = _ from (agree (good u) R ask T).symm]
  change 11/10*(ε*‖D.p‖) < errorOf _ _ _ _ _ _ at hu
  rw [errorOf,as_history] at hu
  exact hu
end Sample
end Saddle.Hard
