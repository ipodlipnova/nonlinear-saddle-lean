import Saddle.TwistedStep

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

def concrete (B : Shape) (hq : 0 < q) (hl : q < 1)
    (hc : 2*q/(1-q^2) = zval B) (e : V n) (he : ‖e‖ = 1)
    (hk : 0 < k) (hK : 10000*((T+1)*(2*(m+1))) ≤ k) (hn : (T+1)*(2*(m+1))+k ≤ n) :
    SystemData B ((m+1)*n) n m T (haar (GroupR (m+1) n)) q where
  task := taskR B hq hl hc e
  center := centerR B q e
  saddle := saddleR B hq hl hc e
  smooth x := realize_smooth (normalized B hq hl hc e x)
  obs := info_meas B hq hl hc e
  point := center_meas B q e
  e := e
  unit := he
  left x z := trail x (argL B z)
  right x z := trail x (argR B z)
  zeroL x := by
    funext j
    simp [trail,argL,leftArg]
  zeroR x := by
    funext j
    simp [trail,argR,rightArg]
  metric := metricR B q e
  expose := by
    intro p hp
    obtain ⟨v,S,h₁,h₂⟩ := read_state he hk hp (info_meas B hq hl hc e)
      (rows_meas.comp (left_meas B)) (rows_meas.comp (right_meas B)) (stepR B hq hl hc e) hn
    refine ⟨_,k,v,hk,hK,S.copies,?_⟩
    intro x
    let z := fun x ↦ p.predict T (p.logbook (fullInfo (taskR B hq hl hc e x)) T)
    exact ⟨read_visible (a:=fun x ↦ argL B (z x)) h₁ x,read_visible (a:=fun x ↦ argR B (z x)) h₂ x⟩

theorem concrete_frames : FrameInput := by
  intro B hz ε _ _
  let q := bilinear (zval B)
  let m := chainLength q ε
  let T := Quadratic.budget q ε
  let K := (T+1)*(2*(m+1))
  let k := 10000*K+1
  let n := K+k
  let j : Fin n := ⟨0,by unfold n k;omega⟩
  let e := (EuclideanSpace.basisFun (Fin n) ℝ) j
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one j
  obtain ⟨hq,hl,hc,_⟩ := bilinear_parameters (show 0 < zval B by linarith)
  exact ⟨(m+1)*n,n,GroupR (m+1) n,inferInstance,haar _,inferInstance,
    ⟨concrete (m:=m) (T:=T) (k:=k) B hq hl hc e he (Nat.succ_pos _) (Nat.le_succ _) le_rfl⟩⟩

theorem fixed_info : FixedInfo := fixed_of_frames concrete_frames
end Saddle.Hard.Rotation

