import Saddle.Lower

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

open Saddle.Oracle Saddle.Resisting Saddle.Normalization
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {B : Shape} {μ ν L H : ℝ} {F : E → E → ℝ} {g h : E → E → E}


namespace Axis
open Saddle.Quadratic Saddle.Hard.Quad

def Solo (a : ℝ) (T : ℕ) :=
  ∃ (d : ℕ) (F : V d → V d → ℝ) (g h : V d → V d → V d) (p : Point (V d))
    (x y : Seq), Good a 1 0 F g h ∧ p.snd = 0 ∧ op g h p = 0 ∧
    (∀ i : Fin d, p.fst i = x i.val) ∧ (∀ i : Fin d, p.snd i = y i.val) ∧
    2*T ≤ d ∧ Resisting.Chain (op g h) (coordPrefix d) T ∧ Tail d T (1/2) x y

theorem single {a : ℝ} (ha : 4 ≤ a) : Solo a (Quadratic.budget (diagonal a) (1/2)) := by
  let ε : ℝ := 1/2
  obtain ⟨hq,hu,ha',_⟩ := diagonal_parameters (show 1 < a by linarith)
  let q := diagonal a
  let m := chainLength q ε
  let W := diag q m
  let Z := base m
  have hd (i) : 0 ≤ W.d i ∧ W.d i ≤ q/(1-q)^2 :=
    (edge_bounds hq hu m i).2.2
  have hz (i) : 0 ≤ Z.d i ∧ Z.d i ≤ 0 := ⟨le_rfl,le_rfl⟩
  have hj (i) : |W.j i| ≤ 0 := abs_zero.le
  obtain ⟨hm,ht,heps⟩ := Quadratic.hidden_tail hq hu (by norm_num : (0:ℝ) < 1/2) le_rfl
  refine ⟨_,Q W Z,gradQ W,gradQ Z,profile q 0 m,(q^·),(fun i ↦ 0*q^i),?_,?_,?_,
    fun _ ↦ rfl,fun _ ↦ rfl,ht.trans (Nat.le_succ _),?_,?_⟩
  · simpa only [mul_zero,add_zero,← mul_div_assoc,q,ha'] using good (W:=W) (Z:=Z) rfl hd hz hj
  · exact PiLp.ext fun i ↦ zero_mul _
  · unfold W Z;rw [diag_eq];exact (stationary_profiles hq hu hm).2
  · unfold W Z;rw [diag_eq];exact diff_support _ _ _
  · simpa [Tail,m,q,ε] using heps

theorem unit {a : ℝ} (ha : 1 ≤ a) : Solo a 0 := by
  let W := diag 0 0
  let Z := base 0
  have hd (i) : 0 ≤ W.d i ∧ W.d i ≤ 0 := by simp [W,Saddle.Hard.Quad.diag,u]
  have hz (i) : 0 ≤ Z.d i ∧ Z.d i ≤ 0 := ⟨le_rfl,le_rfl⟩
  have hj (i) : |W.j i| ≤ 0 := abs_zero.le
  have hh : Good 1 1 0 (Q W Z) (gradQ W) (gradQ Z) := by
    simpa using good (W:=W) (Z:=Z) rfl hd hz hj
  refine ⟨1,Q W Z,gradQ W,gradQ Z,profile 0 0 0,(fun i ↦ (0:ℝ)^i),(fun i ↦ 0*0^i),
    ⟨hh.sm,hh.x.relax ha le_rfl,hh.y⟩,PiLp.ext fun _ ↦ zero_mul _,?_,
    fun _ ↦ rfl,fun _ ↦ rfl,by decide,?_,?_⟩
  · unfold W Z;rw [diag_eq]
    apply same_pair <;> apply PiLp.ext <;> intro i <;> rw [Fin.eq_zero i]
    · change diffRow 0 0 (profile 0 0 0).fst 0 = 0
      simp [diffRow,profile,entry,u]
    · exact zero_mul _
  · intro t ht;omega
  · norm_num [Tail]

theorem half {a : ℝ} (ha : 1 ≤ a) : ∃ T, Solo a T ∧ √a ≤ 64*((T:ℝ)+1) := by
  by_cases hu : 4 ≤ a
  · refine ⟨_,single hu,?_⟩
    have hl := log_half (by norm_num : (0:ℝ) < 1/2) le_rfl
    linarith only [mul_le_mul_of_nonneg_left hl (sqrt_nonneg a),
      diagonal_budget hu (by norm_num : (0:ℝ) < 1/2) le_rfl]
  · refine ⟨_,unit ha,?_⟩
    apply sqrt_le_iff.mpr;norm_num;linarith

def AxisHard (B : Shape) (T : ℕ) :=
  ∃ d : ℕ, ∀ ask out : History (V d) → Point (V d),
    ∃ (w : Full (V d) (V d) B) (r : Point (V d)), r.snd = 0 ∧ StrictAt B.params w.F r ∧
      (1/2) * distance B.params 0 r < distance B.params (out (observations w ask T)) r

theorem hard {T : ℕ} (hw : Solo (B.Lx/B.μx) T) : AxisHard B T := by
  have he : (0:ℝ) ≤ 1/2 := by norm_num
  obtain ⟨d,f,u,v,p,x,y,h0,hz,hp,hx,hy,hd,hc,ht⟩ := hw
  have ha := (one_le_div B.hy).mpr B.hLy
  have hb := div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy))
  have hf' : Good (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy)) f u v :=
    ⟨h0.sm,h0.x.relax le_rfl hb,h0.y.relax ha hb⟩
  refine ⟨d,?_⟩
  intro ask out
  have ht' : (1/2)^2*((∑ i ∈ range d, x i ^2) + ∑ i ∈ range d, y i ^2) <
      (∑ i ∈ Ico (2*T) d, x i^2) + ∑ i ∈ Ico (2*T) d, y i^2 := by
    unfold Tail at ht
    linarith only [ht,show 0 ≤ (1/2)^2*((∑ i ∈ range d, x i ^2) + ∑ i ∈ range d, y i ^2) by positivity]
  obtain ⟨R',hr⟩ := relative_failure T hd (fn f) (op u v) (encode B ask) (encode B out)
    hc p x y hx hy (1/2) he ht'
  have hs : (fromScaled B.params (rotate R' p)).snd = 0 := by
    change (1/√B.μy) • (R'.2 p.snd) = 0
    rw [hz,map_zero,smul_zero]
  refine ⟨hf'.realize R',_,hs,good_saddle hf' R' p hp,?_⟩
  unfold encode at hr
  rw [show decode B (history (fn f) (op u v) (fun l ↦ toScaled B.params (ask (decode B l))) R' T)
    = _ from agree hf' R' ask T] at hr
  rw [← distance_scaled,← distance_scaled,round_trip,
    show toScaled B.params (0 : Point (V d)) = 0 from by apply same_pair <;> simp [toScaled,pair],
    zero_sub,norm_neg]
  exact hr

end Axis
end Saddle.Hard
