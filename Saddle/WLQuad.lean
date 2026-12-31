import Saddle.WLBase

/-! The bilinear chain has the same relative tail in both blocks.
The initial Euclidean norm is fixed before sampling the rotations. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Finset Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Hard.Sample.Frame Saddle.Hard.Rotation Saddle.Normalization
open Saddle.Quadratic Saddle.Energy
variable {n m k T : ℕ} {e : V n} {q ε : ℝ}

local instance WLQuadMS (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance WLQuadBS (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩

private theorem wl_peak (he : ‖e‖ = 1) (q : ℝ) (x : GroupR (m+1) n) :
    ‖peak q e x‖^2 = ∑ i ∈ range (m+1), (q^i)^2 := by
  rw [peak,join_norm,← Fin.sum_univ_eq_sum_range]
  simp only [sol,norm_smul,he,Real.norm_eq_abs,mul_one,sq_abs]

private theorem wl_block {v : Fin k → V n}
    (hq : 0 < q) (hl : q < 1) (he : 0 < ε) (hh : ε ≤ 1/2)
    (hm : m = chainLength q ε) (ht : T = Quadratic.budget q ε)
    (hunit : ‖e‖ = 1) (hv : Orthonormal ℝ v) (hc : leak v e < 1/100)
    (x : GroupR (m+1) n) {μ : ℝ} (hμ : 0 < μ) (z : V ((m+1)*n))
    (hu : visible v (trail x (rows (m+1) n (√μ • z))) m T) :
    (11/10*ε)^2 * ‖unscale μ (peak q e x)‖^2 < ‖z - unscale μ (peak q e x)‖^2 := by
  let a := √μ • z
  have ht' : 2*ε^2*(∑ i ∈ range (m+1), (q^i)^2) <
      ∑ i ∈ Ico (2*T) (m+1), (q^i)^2 := by
    rw [hm,ht]
    exact (Quadratic.hidden_tail hq hl he hh).2.2
  have hs : 0 ≤ ∑ i ∈ Ico (2*T) (m+1), (q^i)^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have aux : layers e q m T (trail x (rows (m+1) n a)) ≤ ‖a - peak q e x‖^2 := by
    rw [parts_norm x,layers]
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (t := range (m+1)) (fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2)
      (fun i _ _ ↦ sq_nonneg _)) ?_
    rw [← Fin.sum_univ_eq_sum_range]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    simp only [map_sub,Pi.sub_apply,peak,LinearEquiv.apply_symm_apply,sol,trail,dif_pos i.isLt]
    rfl
  have hp := (Frame.tail (q:=q) hunit hv hu).trans aux
  have hg : (11/10*ε)^2 * ‖peak q e x‖^2 < ‖a - peak q e x‖^2 := by
    rw [wl_peak hunit]
    linarith only [ht',hp,mul_le_mul_of_nonneg_right hc.le hs,
      mul_nonneg (sq_nonneg ε) (show 0 ≤ ∑ i ∈ range (m+1), (q^i)^2 from
        sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have heq : z = unscale μ a := by
    simp [unscale,a,smul_smul,(sqrt_pos_of_pos hμ).ne']
  have hh' : ‖z - unscale μ (peak q e x)‖ = 1/√μ * ‖a - peak q e x‖ :=
    heq.symm ▸ unscale_dist μ a (peak q e x)
  rw [hh',unscale,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow (1/√μ),
    mul_pow (1/√μ),mul_left_comm]
  exact mul_lt_mul_of_pos_left hg (by positivity)

private theorem wl_center (B : Shape) (he : ‖e‖ = 1) (q : ℝ) (x : GroupR (m+1) n) :
    ‖centerR B q e x‖ = √((1/B.μx + 1/B.μy) * ∑ i ∈ range (m+1), (q^i)^2) := by
  rw [← Real.sqrt_sq (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
  change √(‖unscale B.μx (peak q e x)‖^2 + ‖unscale B.μy (peak q e x)‖^2) = _
  rw [unscale,unscale,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,div_pow,div_pow,one_pow,Real.sq_sqrt B.hx.le,Real.sq_sqrt B.hy.le,
    wl_peak he,add_mul]

private theorem wl_miss (B : Shape) {v : Fin k → V n}
    (hq : 0 < q) (hl : q < 1) (he : 0 < ε) (hh : ε ≤ 1/2)
    (hm : m = chainLength q ε) (ht : T = Quadratic.budget q ε)
    (hunit : ‖e‖ = 1) (hv : Orthonormal ℝ v) (hc : leak v e < 1/100)
    (x : GroupR (m+1) n) (z : Pt ((m+1)*n))
    (hu : visible v (trail x (argL B z)) m T)
    (hw : visible v (trail x (argR B z)) m T) :
    11/10 * (ε*‖centerR B q e x‖) < ‖z - centerR B q e x‖ := by
  have hx := wl_block hq hl he hh hm ht hunit hv hc x B.hx z.fst hu
  have hy := wl_block hq hl he hh hm ht hunit hv hc x B.hy z.snd hw
  have aux := add_lt_add hx hy
  rw [← mul_add] at aux
  have ht' : (11/10 * (ε*‖centerR B q e x‖))^2 < ‖z - centerR B q e x‖^2 := by
    rw [← mul_assoc,mul_pow,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    exact aux
  exact (le_abs_self _).trans_lt ((sq_lt_sq.mp ht').trans_eq (abs_of_nonneg (norm_nonneg _)))

private theorem wl_family (B : Shape) (hq : 0 < q) (hl : q < 1)
    (hc : 2*q/(1-q^2) = zval B) (he : 0 < ε) (hh : ε ≤ 1/2)
    (hm : m = chainLength q ε) (ht : T = Quadratic.budget q ε)
    (hunit : ‖e‖ = 1) (hk : 0 < k) (hK : 10000*((T+1)*(2*(m+1))) ≤ k)
    (hn : (T+1)*(2*(m+1))+k ≤ n) : HasRadius B ε T := by
  let D := concrete B hq hl hc e hunit hk hK hn
  let r := √((1/B.μx + 1/B.μy) * ∑ i ∈ range (m+1), (q^i)^2)
  have hr : 0 < r := by
    have hpos : 0 < ∑ i ∈ range (m+1), (q^i)^2 :=
      sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0,by simp,by simp⟩
    exact sqrt_pos_of_pos (mul_pos (add_pos (one_div_pos.mpr B.hx) (one_div_pos.mpr B.hy)) hpos)
  have hr' (x : GroupR (m+1) n) : ‖D.center x‖ = r := wl_center B hunit q x
  refine ⟨(m+1)*n,r,hr,GroupR (m+1) n,inferInstance,haar _,inferInstance,
    ⟨⟨fun x ↦ widen B (D.task x),D.center,D.saddle,D.smooth,hr',D.obs,D.point,?_⟩⟩⟩
  intro p hp
  obtain ⟨K,k',v,hk',hK',hv,hz⟩ := D.expose p hp
  have hlk := hv.small hk' hK'
  let A := {x | 1/100 ≤ leak (v x) D.e}
  let out := fun x ↦ p.predict T (p.logbook (fullInfo (D.task x)) T)
  let E := {x | 11/10 * (ε*r) < ‖out x - D.center x‖}
  have hs : Set.univ ⊆ A ∪ E := by
    intro x _
    apply or_iff_not_imp_left.mpr
    intro hx
    change 11/10 * (ε*r) < ‖out x - D.center x‖
    rw [← hr' x]
    exact wl_miss B hq hl he hh hm ht hunit (hv.frame x) (lt_of_not_ge hx)
      x (out x) (hz x).1 (hz x).2
  have hu := (measureReal_mono (μ:=haar (GroupR (m+1) n)) hs).trans (measureReal_union_le A E)
  rw [probReal_univ] at hu
  change (haar (GroupR (m+1) n)).real A ≤ _ at hlk
  change _ ≤ (haar (GroupR (m+1) n)).real E
  linarith

/-- Bilinear branch of the absolute Euclidean lower bound, including small c. -/
theorem wl_cross (B : Shape) {ε : ℝ} (hc : 0 < zval B) (he : 0 < ε) (hu : ε ≤ 1/2) :
    HasRadius B ε (Quadratic.budget (bilinear (zval B)) ε) := by
  let q := bilinear (zval B)
  let m := chainLength q ε
  let T := Quadratic.budget q ε
  let K := (T+1)*(2*(m+1))
  let k := 10000*K+1
  let n := K+k
  let j : Fin n := ⟨0,by unfold n k;omega⟩
  let e := (EuclideanSpace.basisFun (Fin n) ℝ) j
  have hunit : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one j
  obtain ⟨hq,hl,hr,_⟩ := bilinear_parameters hc
  exact wl_family (m:=m) (k:=k) B hq hl hr he hu rfl rfl hunit (Nat.succ_pos _)
    (Nat.le_succ _) le_rfl

end Saddle.Hard.Sample
