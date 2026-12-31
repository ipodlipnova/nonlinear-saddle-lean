import Saddle.WLDiagBand

/-! The two diagonal branches use the tridiagonal matrix of the weighted
difference chain. Its saddle lies entirely in the harder player's space. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Finset Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Hard.Rotation Saddle.Quadratic
open scoped ENNReal RealInnerProductSpace
variable {m T : ℕ} {B : Shape} {q μ L ε : ℝ}

namespace WLDiag

def δ (i j : ℕ) : ℝ := if j = i then 1 else 0

theorem read_entry (x : V m) (k : ℕ) :
    (∑ j : Fin m, δ k j.val * x j) = entry x k := by
  by_cases hk : k < m
  · have hs (j : Fin m) : j.val = k ↔ j = ⟨k,hk⟩ := by rw [Fin.ext_iff]
    simp [δ,entry,hk,hs]
  · have hs (j : Fin m) : j.val ≠ k := by omega
    simp [δ,entry,hk,hs]

def row (q : ℝ) (m : ℕ) (j : ℕ) : ℕ → ℝ
  | 0 => δ 0 j + u q m 0 * (δ 0 j - δ 1 j)
  | i+1 => δ (i+1) j - u q m i * (δ i j - δ (i+1) j) +
      u q m (i+1) * (δ (i+1) j - δ (i+2) j)

def mat (q : ℝ) (m : ℕ) : Coeff (m+1) := fun i j ↦ row q m j.val i.val

def source (q : ℝ) (m : ℕ) := -(∑ j ∈ range (m+1), q^j)

theorem rows (q : ℝ) (x : V (m+1)) (i : Fin (m+1)) :
    layerMap (mat q m) x i + (if i.val = 0 then source q m else 0) = diffRow q m x i.val := by
  have he : layerMap (mat q m) x i = ∑ j : Fin (m+1), row q m j.val i.val * x j := by
    change (∑ j : Fin (m+1), if i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 then mat q m i j * x j else 0) = _
    refine sum_congr rfl fun j _ ↦ ?_
    split
    · rfl
    next h =>
      cases hi : i.val with
      | zero =>
        simp only [row,δ,if_neg (show j.val ≠ 0 by omega),if_neg (show j.val ≠ 1 by omega)]
        ring
      | succ k =>
        simp only [row,δ,if_neg (show j.val ≠ k by omega),if_neg (show j.val ≠ k+1 by omega),
          if_neg (show j.val ≠ k+2 by omega)]
        ring
  rw [he]
  cases hi : i.val <;>
    simp only [row,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,read_entry,source,diffRow,Nat.succ_ne_zero,if_false,if_true] <;> ring

theorem grad (q : ℝ) (x : V (m+1)) :
    Quad.gradQ (Quad.diag q m) x 0 = layerMap (mat q m) x + impulse (m+1) (source q m) := by
  have h := congrFun (Quad.diag_eq q m) (pair x 0)
  apply PiLp.ext
  intro i
  exact (congrArg (fun z : Pt (m+1) ↦ z.fst i) h).trans (rows q x i).symm

theorem weight (hμ : 0 < μ) (hr : 1 < L/μ) (m : ℕ) :
    let A := μ • mat (diagonal (L/μ)) m
    AdjointPair (layerMap A) (layerMap A) ∧ BoundsForm (layerMap A) μ L := by
  intro A
  let q := diagonal (L/μ)
  have hg := diagonal_good hr m
  have hl : LinearSlope (fun x ↦ Quad.gradQ (Quad.diag q m) x 0) (mat q m) := by
    intro x v t
    simp only [grad,layer_affine]
    abel
  obtain ⟨hs,hb⟩ := affine_class (hg.x.diff 0) hl (hg.x.model 0)
  have he (x : V (m+1)) : layerMap A x = μ • layerMap (mat q m) x := by
    ext i
    simp only [layerMap,PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    split <;> simp [A,q,mul_assoc]
  constructor
  · intro x y
    rw [he,he,real_inner_smul_left,real_inner_smul_left,hs]
  · intro x
    rw [he,real_inner_smul_left]
    have hh := hb x
    rw [one_mul] at hh
    refine ⟨mul_le_mul_of_nonneg_left hh.1 hμ.le,?_⟩
    exact (mul_le_mul_of_nonneg_left hh.2 hμ.le).trans (by
      rw [← mul_assoc,mul_div_cancel₀ _ hμ.ne'])

def pure (μ : ℝ) (m : ℕ) : Coeff m := fun i j ↦ μ*δ i.val j.val

theorem pure_eq (μ : ℝ) (x : V m) : layerMap (pure μ m) x = μ • x := by
  ext i
  have hh (j : Fin m) : i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 →
      pure μ m i j * x j = if j = i then μ*x j else 0 := by
    intro _
    by_cases h : j = i <;> simp [h,pure,δ,← Fin.ext_iff]
  have hx (j : Fin m) :
      (if i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 then pure μ m i j * x j else 0)
      = if j = i then μ*x j else 0 := by
    split
    · exact hh _ ‹_›
    next h =>
      have : j ≠ i := by rintro rfl;omega
      rw [if_neg this]
  simp only [layerMap,WithLp.ofLp_toLp,hx,sum_ite_eq',mem_univ,if_true,
    PiLp.smul_apply,smul_eq_mul]

theorem pure_control (hl : μ ≤ L) (m : ℕ) :
    AdjointPair (layerMap (pure μ m)) (layerMap (pure μ m)) ∧
    BoundsForm (layerMap (pure μ m)) μ L := by
  constructor
  · intro x y
    rw [pure_eq,pure_eq,real_inner_smul_left,real_inner_smul_left,real_inner_comm]
  · intro x
    rw [pure_eq,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact ⟨le_rfl,mul_le_mul_of_nonneg_right hl (sq_nonneg _)⟩

theorem zero_map (x : V m) : layerMap 0 x = 0 := by
  ext i
  simp [layerMap]

theorem control {A C : Coeff m} (B : Shape) (s t : ℝ)
    (hx : AdjointPair (layerMap A) (layerMap A) ∧ BoundsForm (layerMap A) B.μx B.Lx)
    (hy : AdjointPair (layerMap C) (layerMap C) ∧ BoundsForm (layerMap C) B.μy B.Ly) :
    BandClass B ⟨A,0,0,C,s,t,0⟩ := by
  have h (x : V m) : ‖layerMap 0 x‖ ≤ B.Lxy*‖x‖ := by
    rw [zero_map,norm_zero]
    exact mul_nonneg B.hxy (norm_nonneg _)
  exact ⟨hx.1,hy.1,fun x y ↦ by simp [zero_map],hx.2,hy.2,h,h⟩

def seq (q : ℝ) (m : ℕ) : V (m+1) := (profile q 0 m).fst

theorem pos (q : ℝ) (m : ℕ) : 0 < ‖seq q m‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hh := congrArg (fun z : V (m+1) ↦ z ⟨0,by omega⟩) h
  change q^0 = (0:ℝ) at hh
  norm_num at hh

theorem center (μ : ℝ) (hq : 0 < q) (hl : q < 1) (hm : 0 < m) (i : Fin (m+1)) :
    layerMap (μ • mat q m) (seq q m) i +
      (if i.val = 0 then μ*source q m else 0) = 0 := by
  have h := (stationary_profiles hq hl hm).2
  have hh : diffRow q m (seq q m) i.val = 0 :=
    congrArg (fun z : Pt (m+1) ↦ z.fst i) h
  have he : layerMap (μ • mat q m) (seq q m) = μ • layerMap (mat q m) (seq q m) := by
    ext j
    simp only [layerMap,PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    split <;> simp [mul_assoc]
  rw [← rows] at hh
  rw [he,PiLp.smul_apply,smul_eq_mul]
  simpa only [mul_add,mul_ite,mul_zero] using congrArg (μ * ·) hh

theorem norm_sq (q : ℝ) (m : ℕ) :
    ‖seq q m‖^2 = ∑ i ∈ range (m+1), (q^i)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rfl

theorem suffix (q : ℝ) (m T : ℕ) :
    massFrom T (seq q m) = ∑ i ∈ Ico T (m+1), (q^i)^2 := by
  have h : Ico T (m+1) = (range (m+1)).filter (fun i ↦ T ≤ i) := by
    ext i
    simp [and_comm]
  rw [h,sum_filter,← Fin.sum_univ_eq_sum_range,massFrom,sum_filter]
  rfl

theorem tail (hq : 0 < q) (hl : q < 1) (he : 0 < ε) (hu : ε ≤ 1/2) :
    let m := chainLength q ε
    let T := Quadratic.budget q ε
    2*ε^2*‖seq q m‖^2 < massFrom T (seq q m) := by
  intro m T
  rw [norm_sq,suffix]
  refine (Quadratic.hidden_tail hq hl he hu).2.2.trans_le ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have hh := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨(by omega : T ≤ 2*T).trans hh.1,hh.2⟩
  · exact fun _ _ _ ↦ sq_nonneg _

theorem left {A : Coeff m} {s : ℝ} {a : V m}
    (hx : AdjointPair (layerMap A) (layerMap A) ∧ BoundsForm (layerMap A) B.μx B.Lx)
    (hs : ∀ i : Fin m, layerMap A a i + (if i.val = 0 then s else 0) = 0)
    (hr : 0 < ‖a‖) (he : 0 < ε) (ht : 2*ε^2*‖a‖^2 < massFrom T a) :
    HasRadius B ε T := by
  have hh : ‖pair a (0 : V m)‖ = ‖a‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    change √(‖a‖^2+‖(0: V m)‖^2) = _
    simp
  refine wl_band (a:=a) (b:=0) (control B s 0 hx (pure_control B.hLy m)) ?_
    (hh.symm ▸ hr) he ?_
  · constructor
    · intro i
      simpa only [zero_map,PiLp.zero_apply,add_zero] using hs i
    · intro i
      simp [zero_map,layer_zero]
  · rw [hh]
    simpa [massFrom] using ht

theorem right {A : Coeff m} {s : ℝ} {a : V m}
    (hy : AdjointPair (layerMap A) (layerMap A) ∧ BoundsForm (layerMap A) B.μy B.Ly)
    (hs : ∀ i : Fin m, layerMap A a i + (if i.val = 0 then s else 0) = 0)
    (hr : 0 < ‖a‖) (he : 0 < ε) (ht : 2*ε^2*‖a‖^2 < massFrom T a) :
    HasRadius B ε T := by
  have hh : ‖pair (0 : V m) a‖ = ‖a‖ := by
    rw [WithLp.prod_norm_eq_of_L2]
    change √(‖(0: V m)‖^2+‖a‖^2) = _
    simp
  refine wl_band (a:=0) (b:=a) (control B 0 s (pure_control B.hLx m) hy) ?_
    (hh.symm ▸ hr) he ?_
  · constructor
    · intro i
      simp [zero_map,layer_zero]
    · intro i
      simpa only [zero_map,PiLp.zero_apply,zero_add] using hs i
  · rw [hh]
    simpa [massFrom] using ht

end WLDiag

/-- The diagonal chain is put entirely in the more ill-conditioned block. -/
theorem wl_diag (B : Shape) {ε : ℝ} (ha : 4 ≤ scaleD B) (he : 0 < ε) (hu : ε ≤ 1/2) :
    HasRadius B ε (Quadratic.budget (diagonal (scaleD B)) ε) := by
  have hD : 1 < scaleD B := by linarith
  obtain ⟨hq,hl,_,_⟩ := diagonal_parameters hD
  have hm := (Quadratic.hidden_tail hq hl he hu).1
  have ht := WLDiag.tail hq hl he hu
  rcases le_total (yval B) (xval B) with h | h
  · have hh : scaleD B = B.Lx/B.μx := max_eq_left h
    rw [hh] at hD
    have hc := WLDiag.weight B.hx hD (chainLength (diagonal (scaleD B)) ε)
    rw [← hh] at hc
    exact WLDiag.left hc (WLDiag.center B.μx hq hl hm) (WLDiag.pos _ _) he ht
  · have hh : scaleD B = B.Ly/B.μy := max_eq_right h
    rw [hh] at hD
    have hc := WLDiag.weight B.hy hD (chainLength (diagonal (scaleD B)) ε)
    rw [← hh] at hc
    exact WLDiag.right hc (WLDiag.center B.μy hq hl hm) (WLDiag.pos _ _) he ht

/-- A translated one-layer signed quadratic suffices for the constant lower bound. -/
theorem wl_unit (B : Shape) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/2) :
    HasRadius B ε 0 := by
  refine WLDiag.left (s:=-B.μx) (WLDiag.pure_control B.hLx 1) ?_
    (WLDiag.pos 0 0) he ?_
  · intro i
    rw [WLDiag.pure_eq,Fin.eq_zero i]
    change B.μx * (0:ℝ)^0 + (if (0:ℕ) = 0 then -B.μx else 0) = 0
    simp
  · rw [WLDiag.norm_sq,WLDiag.suffix]
    norm_num
    nlinarith

end Saddle.Hard.Sample
