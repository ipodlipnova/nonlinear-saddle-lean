import Saddle.Tridiagonal

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}
open Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
local instance LayerTailMs (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance LayerTailBs (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩
variable {D T : ℕ} {p : Rules D}
open Saddle.Quadratic Saddle.Energy Finset
variable {q c : ℝ} {B : Shape}

def targetLayers (e : V n) (x : GroupR m n) (a : Fin m → ℝ) :=
  (parts x).symm (fun i ↦ a i • e)

def massFrom (T : ℕ) (a : Fin m → ℝ) :=
  ∑ i ∈ univ.filter (fun i : Fin m ↦ T ≤ i.val), (a i)^2

theorem block_projection {z : GroupR m n → V (m*n)}
    (he : ‖e‖ = 1) (a : Fin m → ℝ) (x : GroupR m n) (hv : Orthonormal ℝ (v x))
    (hf : ∀ i, fixedAt (recAt T e v) i (fun x ↦ rows m n (z x) i)) :
    (1-leak (v x) e)*massFrom T a ≤ ‖z x - targetLayers e x a‖^2 := by
  rw [parts_norm x,targetLayers,map_sub,LinearEquiv.apply_symm_apply,massFrom,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i : Fin m ↦ T ≤ i.val) univ) (fun i _ _ ↦ sq_nonneg _))
  apply sum_le_sum
  intro i hi
  obtain ⟨b,hb⟩ := ((hf i).canonical x).span (mem_filter.mp hi).2
  change _ ≤ ‖(x i)⁻¹ (rows m n (z x) i) - a i • e‖^2
  rw [hb]
  exact projection he hv b (a i)

/-- The tail starts at T, even for an arbitrary pair of target profiles.
There is no stopping, query-length, independence or conditional-law premise
on the unobserved rotations. The only algorithm hypothesis is joint measurability. -/
theorem tridiagonal_tail (H : Band m) (he : ‖e‖ = 1)
    (a b : Fin m → ℝ) (T : ℕ) (hn : 10001*((T+1)*(2*m))+1 ≤ n)
    (p : Rules (m*n)) (hp : JointRules (fun _ : Unit ↦ p)) :
    let z := fun x ↦ p.predict T (p.logbook (bandInfo H e x) T)
    99/100 ≤ (haar (GroupR m n)).real
      {x | 99/100 * (massFrom T a + massFrom T b) ≤
        ‖z x - pair (targetLayers e x a) (targetLayers e x b)‖^2} := by
  intro z
  let K := (T+1)*(2*m)
  let k := 10000*K+1
  have hk : 0 < k := Nat.succ_pos _
  have hn' : (T+1)*(2*m) + k ≤ n := by unfold k K;omega
  have hx : Measurable (rowX (m:=m) (n:=n)) :=
    rows_meas.comp (WithLp.continuous_fst 2 _ _).measurable
  have hy : Measurable (rowY (m:=m) (n:=n)) :=
    rows_meas.comp (WithLp.continuous_snd 2 _ _).measurable
  obtain ⟨w,W,h₁,h₂⟩ := read_state he hk hp (band_meas H e) hx hy (band_step H e) hn'
  let A := {x | 1/100 ≤ leak (w x) e}
  let E := {x | 99/100 * (massFrom T a + massFrom T b) ≤
    ‖z x - pair (targetLayers e x a) (targetLayers e x b)‖^2}
  have hh : Set.univ ⊆ A ∪ E := by
    intro x _
    apply or_iff_not_imp_left.mpr
    intro h
    have hu : 99/100 ≤ 1 - leak (w x) e := by
      change ¬ 1/100 ≤ leak (w x) e at h
      linarith
    have hmass (a : Fin m → ℝ) : 0 ≤ massFrom T a := sum_nonneg fun _ _ ↦ sq_nonneg _
    apply le_trans (mul_le_mul_of_nonneg_right hu (add_nonneg (hmass a) (hmass b)))
    rw [mul_add,WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add
      (block_projection (z:=fun x ↦ (z x).fst) he a x (W.copies.frame x) h₁)
      (block_projection (z:=fun x ↦ (z x).snd) he b x (W.copies.frame x) h₂)
  have hu := (measureReal_mono (μ:=haar (GroupR m n)) hh).trans (measureReal_union_le A E)
  rw [probReal_univ] at hu
  have hl : (haar (GroupR m n)).real A ≤ 1/100 := W.copies.small hk (Nat.le_succ _)
  change 99/100 ≤ (haar (GroupR m n)).real E
  linarith
end Saddle.Hard.Rotation

