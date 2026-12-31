import Saddle.LayerTail
noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {B : Oracle.Shape}
open Saddle.Hard.Sample.Frame Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
variable {e : V n} {H : Band m}

/-- The four layerMap layer matrices use the signed field convention. -/
def layerMap (A : Coeff m) (a : V m) : V m :=
  WithLp.toLp 2 fun i ↦ ∑ j, if i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 then A i j * a j else 0

def column (x : GroupR m n) (a : V (m*n)) (j : Fin n) : V m :=
  WithLp.toLp 2 fun i ↦ parts x a i j

theorem col_inner (x : GroupR m n) (a b : V (m*n)) :
    ⟪a,b⟫ = ∑ j, ⟪column x a j,column x b j⟫ := by
  rw [parts_inner x]
  simp only [PiLp.inner_apply]
  rw [sum_comm]
  rfl

theorem col_norm (x : GroupR m n) (a : V (m*n)) :
    ‖a‖^2 = ∑ j, ‖column x a j‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using col_inner x a a

theorem col_part (A : Coeff m) (x : GroupR m n) (a : V (m*n)) (j : Fin n) :
    column x (linearPart A x a) j = layerMap A (column x a j) := by
  ext i
  simp only [column,layerMap,linearPart,LinearEquiv.apply_symm_apply,WithLp.ofLp_toLp]
  unfold applyBand
  let pr : V n →L[ℝ] ℝ := EuclideanSpace.proj j
  change pr (∑ k, if i.val ≤ k.val+1 ∧ k.val ≤ i.val+1 then A i k • parts x a k else 0) = _
  rw [map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  split <;> rfl

theorem lin_sub (A : Coeff m) (x : GroupR m n) (a b : V (m*n)) :
    linearPart A x (a-b) = linearPart A x a - linearPart A x b := by
  unfold linearPart
  rw [map_sub,← map_sub (parts x).symm]
  congr 1
  funext i
  simp only [applyBand,Pi.sub_apply,← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  split <;> simp [smul_sub]

def AdjointPair {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (F G : X → X) := ∀ a b, ⟪F a,b⟫ = ⟪G b,a⟫
def SkewPair {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (F G : X → X) := ∀ a b, ⟪F a,b⟫ = -⟪G b,a⟫
def BoundsForm {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (F : X → X) (μ L : ℝ) :=
  ∀ a, μ*‖a‖^2 ≤ ⟪F a,a⟫ ∧ ⟪F a,a⟫ ≤ L*‖a‖^2

/-- Curvature hypotheses on the original matrices, before replication. -/
structure BandClass (B : Shape) (H : Band m) : Prop where
  sx : AdjointPair (layerMap H.xx) (layerMap H.xx)
  sy : AdjointPair (layerMap H.yy) (layerMap H.yy)
  mixed : SkewPair (layerMap H.xy) (layerMap H.yx)
  dx : BoundsForm (layerMap H.xx) B.μx B.Lx
  dy : BoundsForm (layerMap H.yy) B.μy B.Ly
  xy : ∀ a, ‖layerMap H.xy a‖ ≤ B.Lxy * ‖a‖
  yx : ∀ a, ‖layerMap H.yx a‖ ≤ B.Lxy * ‖a‖

theorem lift_adj {A : Coeff m} (hs : AdjointPair (layerMap A) (layerMap A)) (x : GroupR m n) :
    AdjointPair (linearPart A x) (linearPart A x) := by
  intro a b
  rw [col_inner x,col_inner x _ a]
  exact sum_congr rfl fun i _ ↦ by rw [col_part,col_part,hs]

theorem lift_skew {A C : Coeff m} (hs : SkewPair (layerMap A) (layerMap C)) (x : GroupR m n) :
    SkewPair (linearPart A x) (linearPart C x) := by
  intro a b
  rw [col_inner x,col_inner x _ a,← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [col_part,col_part,hs]

theorem lift_bounds {A : Coeff m} {μ L : ℝ} (hs : BoundsForm (layerMap A) μ L)
    (x : GroupR m n) : BoundsForm (linearPart A x) μ L := by
  intro a
  rw [col_inner x,col_norm x a,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ ↦ by rw [col_part];exact (hs _).1,
    sum_le_sum fun i _ ↦ by rw [col_part];exact (hs _).2⟩

theorem lift_cross {A : Coeff m} {L : ℝ} (hl : 0 ≤ L)
    (hs : ∀ a, ‖layerMap A a‖ ≤ L*‖a‖) (x : GroupR m n) (a : V (m*n)) :
    ‖linearPart A x a‖ ≤ L * ‖a‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,col_norm x,col_norm x a,mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [col_part,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hs _) 2

end Saddle.Hard.Rotation

