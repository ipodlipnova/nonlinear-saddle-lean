import Saddle.BandModel
import Saddle.TraceJoint
noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {B : Oracle.Shape}
open Saddle.Hard.Sample.Frame Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
variable {e : V n} {H : Band m}

/-- The two stationarity equations in the original tridiagonal problem. -/
def Center (H : Band m) (a b : V m) : Prop :=
  (∀ i, layerMap H.xx a i + layerMap H.xy b i +
    (if i.val = 0 then H.bx else 0) = 0) ∧
  (∀ i, layerMap H.yx a i + layerMap H.yy b i +
    (if i.val = 0 then H.by' else 0) = 0)

def pole (e : V n) (x : GroupR m n) (a b : V m) :=
  pair (targetLayers e x a) (targetLayers e x b)

theorem lift_apply (A : Coeff m) (x : GroupR m n) (e : V n) (a : V m) (i : Fin m) :
    parts x (linearPart A x (targetLayers e x a)) i = layerMap A a i • e := by
  simp only [linearPart,targetLayers,LinearEquiv.apply_symm_apply,applyBand,layerMap,
    WithLp.ofLp_toLp,sum_smul]
  refine sum_congr rfl fun j _ ↦ ?_
  split <;> simp [mul_smul]

theorem lift_zero (A C : Coeff m) (s : ℝ) (x : GroupR m n) (e : V n) (a b : V m)
    (h : ∀ i, layerMap A a i + layerMap C b i + (if i.val = 0 then s else 0) = 0) :
    linearPart A x (targetLayers e x a) + linearPart C x (targetLayers e x b) +
      s • edge e x = 0 := by
  apply (parts x).injective
  rw [map_add,map_add,map_smul,map_zero]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,lift_apply,edge,
    LinearEquiv.apply_symm_apply,anchor]
  have hi := congrArg (fun u : ℝ ↦ u • e) (h i)
  by_cases he : i.val = 0 <;> simpa only [he,if_true,if_false,add_smul,zero_smul,smul_zero] using hi

theorem band_saddle (h : BandClass B H) {a b : V m} (hs : Center H a b)
    (e : V n) (x : GroupR m n) : SaddleAt (bandTask h e x).F (pole e x a b) := by
  let w := bandTask h e x
  let z := pole e x a b
  have hx : w.gx z.fst z.snd = 0 := lift_zero _ _ _ x e a b hs.1
  have hy : w.gy z.fst z.snd = 0 := lift_zero _ _ _ x e a b hs.2
  intro u v
  have hu := (w.modelX z.snd z.fst u).1
  have hv := (w.modelY z.fst z.snd v).1
  dsimp only at hu hv
  rw [hx,inner_zero_left,add_zero] at hu
  rw [hy,inner_zero_left,add_zero] at hv
  change w.F z.fst v ≤ w.F z.fst z.snd ∧ w.F z.fst z.snd ≤ w.F u z.snd
  have hx' := B.hx
  have hy' := B.hy
  constructor
  · linarith only [hv,show 0 ≤ B.μy/2*‖v-z.snd‖^2 by positivity]
  · exact (le_add_of_nonneg_right (by positivity)).trans hu

theorem pole_norm (he : ‖e‖ = 1) (x : GroupR m n) (a : V m) :
    ‖targetLayers e x a‖^2 = ‖a‖^2 := by
  rw [targetLayers,join_norm,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [norm_smul,he,mul_one,real_inner_self_eq_norm_sq]

theorem pole_length (he : ‖e‖ = 1) (x : GroupR m n) (a b : V m) :
    ‖pole e x a b‖ = ‖pair a b‖ := by
  simp only [WithLp.prod_norm_eq_of_L2]
  change √(‖targetLayers e x a‖^2 + ‖targetLayers e x b‖^2) = √(‖a‖^2+‖b‖^2)
  rw [pole_norm he,pole_norm he]

/-- The distribution for Lemma 9.3 uses the same class B for every rotation.
The policy sees the value as well as both signed derivatives. -/
theorem paper_band (h : BandClass B H) {a b : V m} (hs : Center H a b) (T : ℕ) :
    ∃ (n : ℕ) (e : V n), ‖e‖ = 1 ∧
      (∀ x : GroupR m n, SaddleAt (bandTask h e x).F (pole e x a b) ∧
        ‖pole e x a b‖ = ‖pair a b‖) ∧
      ∀ p : Rules (m*n), FiniteHistory (fun _ : Unit ↦ p) →
      let z := fun x ↦ p.predict T (p.logbook (fullInfo (bandTask h e x)) T)
      99/100 ≤ (haar (GroupR m n)).real
        {x | 99/100 * (massFrom T a + massFrom T b) ≤ ‖z x - pole e x a b‖^2} := by
  let n := 10001*((T+1)*(2*m))+1
  let j : Fin n := ⟨0,Nat.succ_pos _⟩
  let e := (EuclideanSpace.basisFun (Fin n) ℝ) j
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one j
  exact ⟨n,e,he,fun x ↦ ⟨band_saddle h hs e x,pole_length he x a b⟩,
    fun p hp ↦ tridiagonal_tail H he a b T le_rfl p ((joint_iff_finite _).mpr hp)⟩

end Saddle.Hard.Rotation

