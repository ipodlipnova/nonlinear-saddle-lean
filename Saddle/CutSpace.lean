import Saddle.CutPull
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace ContDiff
open Saddle.Resisting Saddle.Oracle Saddle.Simulation Saddle.Chain
variable {d m k i j : ℕ} {a b c η H A : ℝ}
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def padPositive {n d : ℕ} (hp : 0 < n) (h : n ≤ d) : V n →ₗᵢ[ℝ] V d := by
  cases n with
  | zero => omega
  | succ n => exact includeBlock h

/-- Each player has its own target space. Send the image of its prescribed frame
to the standard first coordinates of one sufficiently large Euclidean space. -/
theorem align [FiniteDimensional ℝ X] (U : V (m+1) →ₗᵢ[ℝ] X)
    (hd : Module.finrank ℝ X ≤ d) :
    ∃ I : X →ₗᵢ[ℝ] V d, (∀ v, I (U v) = writePart 1 v) ∧
      ∀ x, readPart m 1 (I x) = ContinuousLinearMap.adjoint U.toContinuousLinearMap x := by
  let B := (stdOrthonormalBasis ℝ X).repr.toLinearIsometry
  have hm := dimension (B.comp U)
  let E := (padPositive (Nat.zero_lt_succ m |>.trans_le hm) hd).comp B
  obtain ⟨R,hr,_⟩ := extendBlock (E.comp U)
  let I := R.symm.toLinearIsometry.comp E
  have hI (v : V (m+1)) : I (U v) = writePart 1 v := by
    change R.symm ((E.comp U) v) = _
    rw [← hr,R.symm_apply_apply]
  refine ⟨I,hI,?_⟩
  intro x
  apply ext_inner_left ℝ
  intro v
  rw [← include_inner (hm.trans hd),← hI, I.inner_map_map]
  exact (ContinuousLinearMap.adjoint_inner_right U.toContinuousLinearMap v x).symm

omit [CompleteSpace X] in
theorem align_dim [FiniteDimensional ℝ X] (U : V (m+1) →ₗᵢ[ℝ] X) :
    m+1 ≤ Module.finrank ℝ X :=
  dimension ((stdOrthonormalBasis ℝ X).repr.toLinearIsometry.comp U)

def planted (U : V (m+1) →ₗᵢ[ℝ] X) (W : V (m+1) →ₗᵢ[ℝ] Y) (p : Pt (m+1)) :=
  pair (U p.fst) (W p.snd)

def projected (U : V (m+1) →ₗᵢ[ℝ] X) (W : V (m+1) →ₗᵢ[ℝ] Y) (x : X) (y : Y) :=
  pair (ContinuousLinearMap.adjoint U.toContinuousLinearMap x)
    (ContinuousLinearMap.adjoint W.toContinuousLinearMap y)

def localFormula (ξ : ℝ → ℝ) (f : Pt (m+1) → ℝ)
    (U : V (m+1) →ₗᵢ[ℝ] X) (W : V (m+1) →ₗᵢ[ℝ] Y) (x : X) (y : Y) :=
  ‖x‖^2 - ‖y‖^2 + ξ ‖pair x y‖ * f (projected U W x y)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem pair_I (I : X →ₗᵢ[ℝ] V d) (J : Y →ₗᵢ[ℝ] V d) (x : X) (y : Y) :
    ‖pair (I x) (J y)‖ = ‖pair x y‖ := by
  rw [WithLp.prod_norm_eq_of_L2,WithLp.prod_norm_eq_of_L2]
  change √(‖I x‖^2 + ‖J y‖^2) = √(‖x‖^2 + ‖y‖^2)
  rw [I.norm_map,J.norm_map]

end Saddle.Hard.Sample
