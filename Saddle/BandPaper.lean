import Saddle.BandInput
import Saddle.TraceCanonical
noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter Finset Saddle.Normalization
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {B : Oracle.Shape}
open Saddle.Hard.Sample.Frame Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
variable {H : Band m} {w : Full (V m) (V m) B}
local instance LayerMs (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance LayerBs (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩

theorem pole_meas (e : V n) (a b : V m) :
    Measurable (fun x : GroupR m n ↦ pole e x a b) := by
  have hm (r : V m) : Measurable (fun x : GroupR m n ↦ targetLayers e x r) :=
    join_meas measurable_id (measurable_const (a := fun i ↦ r i • e))
  have hc : Continuous (fun z : V (m*n) × V (m*n) ↦ pair z.1 z.2) := by
    unfold pair
    fun_prop
  exact hc.measurable.comp ((hm a).prodMk (hm b))

theorem stop_output {p : Rules d} {o : Access d} {T : ℕ}
    (h : ∃ t ≤ T, p.stops o t) :
    p.predict T (p.logbook o T) = p.out (p.logbook o (p.index o)) := by
  obtain ⟨t,ht,hs⟩ := h
  have hf := Rules.index_first (p := p) (o := o) ⟨t,hs⟩
  apply Rules.predict_eq p o hf
  by_contra! hlt
  exact Bool.noConfusion (hs.symm.trans (hf.2 t (ht.trans_lt hlt)))

/-- Quantitative version of Lemma 9.3. Here m counts layers, n is the
dimension per layer, and (T+1)*(2*m) includes both vectors of the output. -/
theorem layered_tail_at (h : Layered w H) {p : Pt m} (hs : SaddleAt w.F p) (T : ℕ)
    {e : V n} (he : ‖e‖ = 1) (hn : 10001*((T+1)*(2*m))+1 ≤ n) :
    (∀ x : GroupR m n, SaddleAt (bandTask h.controls e x).F (pole e x p.fst p.snd) ∧
        ‖pole e x p.fst p.snd‖ = ‖p‖) ∧
      ∀ q : Rules (m*n), FiniteHistory (fun _ : Unit ↦ q) →
      let o := fun x ↦ fullInfo (bandTask h.controls e x)
      (∀ x, ∃ t ≤ T, q.stops (o x) t) →
      let z := fun x ↦ q.out (q.logbook (o x) (q.index (o x)))
      let E := {x | 99/100 * (massFrom T p.fst + massFrom T p.snd) ≤
          ‖z x - pole e x p.fst p.snd‖^2}
      MeasurableSet E ∧ 99/100 ≤ (haar (GroupR m n)).real E := by
  refine ⟨fun x ↦ ⟨band_saddle h.controls (h.center hs) e x,
    pole_length he x p.fst p.snd⟩, ?_⟩
  intro q hm o hc z E
  have hz : (fun x ↦ q.predict T (q.logbook (o x) T)) = z :=
    funext fun x ↦ stop_output (hc x)
  have hv : Measurable z := by
    rw [← hz]
    exact predict_meas ((joint_iff_finite _).mpr hm) (band_meas H e) T
  refine ⟨measurableSet_le measurable_const ((hv.sub (pole_meas e p.fst p.snd)).norm.pow_const 2),?_⟩
  unfold E
  rw [← hz]
  exact tridiagonal_tail H he p.fst p.snd T hn q ((joint_iff_finite _).mpr hm)

/-- Lemma 9.3 for a quadratic supplied by its signed affine oracle. The event is
measurable, and uses the actual output even if the algorithm stops before T. -/
theorem layered_tail (h : Layered w H) {p : Pt m} (hs : SaddleAt w.F p) (T : ℕ) :
    ∃ (n : ℕ) (e : V n), ‖e‖ = 1 ∧
      (∀ x : GroupR m n, SaddleAt (bandTask h.controls e x).F (pole e x p.fst p.snd) ∧
        ‖pole e x p.fst p.snd‖ = ‖p‖) ∧
      ∀ q : Rules (m*n), FiniteHistory (fun _ : Unit ↦ q) →
      let o := fun x ↦ fullInfo (bandTask h.controls e x)
      (∀ x, ∃ t ≤ T, q.stops (o x) t) →
      let z := fun x ↦ q.out (q.logbook (o x) (q.index (o x)))
      let E := {x | 99/100 * (massFrom T p.fst + massFrom T p.snd) ≤
          ‖z x - pole e x p.fst p.snd‖^2}
      MeasurableSet E ∧ 99/100 ≤ (haar (GroupR m n)).real E := by
  let n := 10001*((T+1)*(2*m))+1
  let j : Fin n := ⟨0,Nat.succ_pos _⟩
  let e := (EuclideanSpace.basisFun (Fin n) ℝ) j
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one j
  exact ⟨n,e,he,layered_tail_at h hs T he le_rfl⟩

end Saddle.Hard.Rotation
