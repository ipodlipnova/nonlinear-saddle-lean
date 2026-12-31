import Saddle.Links

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}
open Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
local instance (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩
variable {D T : ℕ} {p : Rules D}
open Saddle.Quadratic Saddle.Energy Finset
variable {q c : ℝ} {B : Shape}

def coupling (q : ℝ) (x : GroupR (m+1) n) : V ((m+1)*n) →L[ℝ] V ((m+1)*n) :=
  ((parts x).symm.toLinearMap.comp ((skewL q m n).comp (parts x).toLinearMap)).toContinuousLinearMap

theorem coupling_app (q : ℝ) (x : GroupR (m+1) n) (a : V ((m+1)*n)) :
    coupling q x a = (parts x).symm (skewL q m n (parts x a)) := rfl

theorem coupling_meas {x : X → GroupR (m+1) n} {a : X → V ((m+1)*n)}
    (hx : Measurable x) (ha : Measurable a) : Measurable (fun y ↦ coupling q (x y) (a y)) :=
  join_meas hx ((skewL q m n).continuous_of_finiteDimensional.measurable.comp (parts_meas hx ha))

theorem coupling_skew (q : ℝ) (x : GroupR (m+1) n) (a b : V ((m+1)*n)) :
    ⟪coupling q x a,b⟫ = -⟪coupling q x b,a⟫ := by
  rw [parts_inner x,parts_inner x (coupling q x b)]
  simp only [coupling_app,LinearEquiv.apply_symm_apply]
  exact links_skew q _ _

theorem coupling_norm (hq : 0 < q) (hl : q < 1) (hc : 2*q/(1-q^2) = c)
    (x : GroupR (m+1) n) (a : V ((m+1)*n)) : ‖coupling q x a‖ ≤ c*‖a‖ := by
  have hn : 0 ≤ q/(1-q^2) := div_nonneg hq.le
    (sub_nonneg.mpr (pow_le_one₀ hq.le hl.le))
  have aux (b : Bundle (m+1) n)
      (h : ∑ i, ‖b i‖^2 ≤ (q/(1-q^2))^2 * ∑ i, ‖parts x a i‖^2) :
      ‖(parts x).symm b‖ ≤ q/(1-q^2) * ‖a‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hn (norm_nonneg _))
    rw [join_norm,mul_pow,parts_norm x a]
    exact h
  change ‖(parts x).symm (up q (parts x a) - down q (parts x a))‖ ≤ _
  rw [map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (aux _ (up_sq hq hl _))
    (aux _ (down_sq hq hl _))).trans ?_)
  rw [← hc]
  exact le_of_eq (by ring)

def src (q : ℝ) (e : V n) (m : ℕ) : Bundle (m+1) n :=
  fun i ↦ if i.val = 0 then (1+q*J q m 0) • e else 0
def sol (q : ℝ) (e : V n) (m : ℕ) : Bundle (m+1) n :=
  fun i ↦ q^i.val • e

theorem up_sol (q : ℝ) (e : V n) (i : Fin (m+1)) :
    up q (sol q e m) i = (J q m i.val * q^(i.val+1)) • e := by
  unfold up
  split
  · simp [sol,smul_smul]
  next h =>
    rw [show i.val = m by omega,(terminal q m).1,zero_mul,zero_smul]

theorem stationary (hq : 0 < q) (hl : q < 1) (e : V n) (m : ℕ) :
    sol q e m + skewL q m n (sol q e m) = src q e m := by
  change sol q e m + (up q (sol q e m) - down q (sol q e m)) = _
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,up_sol]
  cases i using Fin.cases with
  | zero =>
    rw [down_zero,sub_zero]
    simp [sol,src,add_smul,mul_comm q]
  | succ i =>
    rw [down_succ]
    simp only [sol,src,Fin.val_succ,Fin.val_castSucc,Nat.succ_ne_zero,if_false,smul_smul,
      ← sub_smul,← add_smul]
    have h := bilinear_stationarity hq hl i.isLt
    rw [show q^(i.val+1)+(J q m (i.val+1)*q^(i.val+1+1)-J q m i.val*q^i.val) = 0
      by linarith only [h],zero_smul]

def forcing (q : ℝ) (e : V n) (x : GroupR (m+1) n) := (parts x).symm (src q e m)
def peak (q : ℝ) (e : V n) (x : GroupR (m+1) n) := (parts x).symm (sol q e m)

theorem peak_eq (hq : 0 < q) (hl : q < 1) (e : V n) (x : GroupR (m+1) n) :
    peak q e x + coupling q x (peak q e x) = forcing q e x := by
  rw [peak,coupling_app,LinearEquiv.apply_symm_apply,← map_add,stationary hq hl,forcing]

end Saddle.Hard.Rotation

