import Saddle.BandSaddle
noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {B : Oracle.Shape}
open Saddle.Hard.Sample.Frame Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
variable {H : Band m} {w : Full (V m) (V m) B}

theorem layer_affine (A : Coeff m) (x v : V m) (t : ℝ) :
    layerMap A (x + t • v) = layerMap A x + t • layerMap A v := by
  ext i
  simp only [layerMap,PiLp.add_apply,PiLp.smul_apply,WithLp.ofLp_toLp,
    smul_eq_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> ring

def impulse (m : ℕ) (s : ℝ) : V m := WithLp.toLp 2 fun i ↦ if i.val = 0 then s else 0

/-- Only the signed partial gradients of the input quadratic are specified.
The symmetry, spectral bounds and stationarity equations are consequences. -/
structure Layered (w : Full (V m) (V m) B) (H : Band m) : Prop where
  x : ∀ u v, w.gx u v = layerMap H.xx u + layerMap H.xy v + impulse m H.bx
  y : ∀ u v, w.gy u v = layerMap H.yx u + layerMap H.yy v + impulse m H.by'
  origin : w.F 0 0 = H.constant

def LinearSlope (g : V m → V m) (A : Coeff m) :=
  ∀ x v (t : ℝ), g (x + t • v) = g x + t • layerMap A v

theorem affine_increment {g : V m → V m} {A : Coeff m} {f : V m → ℝ}
    (hf : ∀ x, HasGradientAt f (g x) x) (hg : LinearSlope g A) (x v : V m) :
    f (x+v) = f x + ⟪g x,v⟫ + ⟪layerMap A v,v⟫ / 2 := by
  let a := ⟪g x,v⟫
  let b := ⟪layerMap A v,v⟫
  let F := fun t : ℝ ↦ f (x + t • v) - (t*a + t^2*(b/2))
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    have hh := (line_derivative hf x v t).sub
      (((hasDerivAt_id' t).mul_const a).add (((hasDerivAt_id' t).pow 2).mul_const (b/2)))
    rw [hg,inner_add_left,real_inner_smul_left] at hh
    convert! hh using 1
    unfold a b
    ring
  have he := is_const_of_deriv_eq_zero (f := F) (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) 1 0
  simp [F,a,b] at he
  linarith only [he]

theorem affine_class {g : V m → V m} {A : Coeff m} {f : V m → ℝ} {μ L : ℝ}
    (hf : ∀ x, HasGradientAt f (g x) x) (hg : LinearSlope g A) (hm : Models f g μ L) :
    AdjointPair (layerMap A) (layerMap A) ∧ BoundsForm (layerMap A) μ L := by
  have h (x : V m) := affine_increment hf hg 0 x
  simp only [zero_add] at h
  constructor
  · intro x y
    have h₁ := affine_increment hf hg x y
    have h₂ := affine_increment hf hg y x
    have he (v : V m) := hg 0 v 1
    simp only [zero_add,one_smul] at he
    rw [he x,inner_add_left] at h₁
    rw [he y,inner_add_left,add_comm y x] at h₂
    linarith only [h x,h y,h₁,h₂]
  · intro x
    obtain ⟨hl,hu⟩ := hm 0 x
    rw [sub_zero] at hl hu
    constructor <;> linarith only [h x,hl,hu]

end Saddle.Hard.Rotation
