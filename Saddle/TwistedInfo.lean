import Saddle.TwistedGood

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

def leftArg (B : Shape) (z : Pt D) := √B.μx • z.fst
def rightArg (B : Shape) (z : Pt D) := √B.μy • z.snd
def combine (B : Shape) (a : Pt D × V D × V D × V D) : ℝ × Pt D :=
  let u := leftArg B a.1
  let y := rightArg B a.1
  let b := a.2.1
  let r := a.2.2.1
  let s := a.2.2.2
  (quad 1 u + ⟪s-b,u⟫ + (⟪b,y⟫ - quad 1 y),
    pair (√B.μx • (u+(s-b))) (√B.μy • (y+(r-b))))

theorem infoR (B : Shape) (hq : 0 < q) (hl : q < 1)
    (hc : 2*q/(1-q^2) = zval B) (e : V n) (x : GroupR (m+1) n) (z : Pt ((m+1)*n)) :
    fullInfo (taskR B hq hl hc e x) z = combine B
      (z,forcing q e x,coupling q x (leftArg B z),coupling q x (rightArg B z)) := rfl

theorem combine_meas (B : Shape) : Measurable (combine (D:=D) B) := by
  apply Continuous.measurable
  unfold combine leftArg rightArg quad pair
  fun_prop

theorem left_meas (B : Shape) : Measurable (leftArg (D:=D) B) := by
  apply Continuous.measurable;unfold leftArg;fun_prop

theorem right_meas (B : Shape) : Measurable (rightArg (D:=D) B) := by
  apply Continuous.measurable;unfold rightArg;fun_prop

theorem info_meas (B : Shape) (hq : 0 < q) (hl : q < 1)
    (hc : 2*q/(1-q^2) = zval B) (e : V n) :
    Measurable (fun z : GroupR (m+1) n × Pt ((m+1)*n) ↦
      fullInfo (taskR B hq hl hc e z.1) z.2) := by
  simp only [infoR]
  exact (combine_meas B).comp (measurable_snd.prodMk
    ((join_meas measurable_fst (measurable_const (a:=src q e m))).prodMk
    ((coupling_meas (q:=q) measurable_fst ((left_meas B).comp measurable_snd)).prodMk
     (coupling_meas (q:=q) measurable_fst ((right_meas B).comp measurable_snd)))))

theorem center_meas (B : Shape) (q : ℝ) (e : V n) :
    Measurable (centerR (m:=m) B q e) := by
  have hc : Continuous (fun z : V ((m+1)*n) ↦ fromScaled (tight B).params (pair z z)) := by
    unfold fromScaled pair Normalization.unscale;fun_prop
  exact hc.measurable.comp (join_meas measurable_id (measurable_const (a:=sol q e m)))

def argL (B : Shape) (z : Pt ((m+1)*n)) := rows (m+1) n (leftArg B z)
def argR (B : Shape) (z : Pt ((m+1)*n)) := rows (m+1) n (rightArg B z)

theorem metricR (B : Shape) (q : ℝ) (e : V n) (x : GroupR (m+1) n) (z : Pt ((m+1)*n)) :
    distance (tight B).params z (centerR B q e x)^2 =
       gapPair e q (trail x (argL B z)) (trail x (argR B z)) m := by
  rw [← distance_scaled,centerR,round_trip,WithLp.prod_norm_sq_eq_of_L2]
  change ‖leftArg B z - peak q e x‖^2 + ‖rightArg B z - peak q e x‖^2 = _
  rw [parts_norm x,parts_norm x (rightArg B z - peak q e x),← sum_add_distrib]
  unfold gapPair energyPair
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [map_sub,Pi.sub_apply,peak,LinearEquiv.apply_symm_apply,sol,trail,dif_pos i.isLt]
  rfl
end Saddle.Hard.Rotation

