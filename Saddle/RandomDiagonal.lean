import Saddle.MixedRandom

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

variable {a b c δ M A H : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → ℝ}

open Saddle.Quadratic Saddle.Hard.Quad

theorem coord_saddle {f : V d → V d → ℝ} {g h : V d → V d → V d} {z : Pt d}
    (hf : Good a b c f g h) (hs : op g h z = 0) : SaddleAt f z := by
  intro x y
  have hx := (hf.x.model z.snd z.fst x).1
  have hy := (hf.y.model z.fst z.snd y).1
  dsimp only at hx hy
  rw [show g z.fst z.snd = 0 from congrArg (fun p : Pt d ↦ p.fst) hs,inner_zero_left] at hx
  rw [show h z.snd z.fst = 0 from congrArg (fun p : Pt d ↦ p.snd) hs,inner_zero_left] at hy
  constructor <;> linarith only [hx,hy,sq_nonneg ‖x-z.fst‖,sq_nonneg ‖y-z.snd‖]

theorem diagonal_good (ha : 1 < a) (m : ℕ) :
    let q := diagonal a
    let W := Saddle.Hard.Quad.diag q m
    Good a 1 1 (Q W (base m)) (gradQ W) (gradQ (base m)) := by
  intro q W
  obtain ⟨hq,hu,ha',_⟩ := diagonal_parameters ha
  have hd (i) : 0 ≤ W.d i ∧ W.d i ≤ q/(1-q)^2 :=
    (edge_bounds hq hu m i).2.2
  have hz (i) : 0 ≤ (base m).d i ∧ (base m).d i ≤ 0 := ⟨le_rfl,le_rfl⟩
  have hj (i) : |W.j i| ≤ 1/2 := by change |(0:ℝ)| ≤ _;norm_num
  have hg := Quad.good (W:=W) (Z:=base m) rfl hd hz hj
  rw [mul_zero,add_zero,show (2:ℝ)*(1/2) = 1 by norm_num,← mul_div_assoc] at hg
  rw [show 1+4*q/(1-q)^2 = a from ha'] at hg
  exact hg

theorem diag_flat (ha : 1 < a) (m : ℕ) :
    Flat (residual (Q (Saddle.Hard.Quad.diag (diagonal a) m) (base m))) := by
  apply flat_of_support (diagonal_good ha m)
  intro k x y hx hy
  let q := diagonal a
  change Supported (coordPrefix (m+1) (k+1))
    (op (gradQ (Saddle.Hard.Quad.diag q m)) (gradQ (base m)) (pair x y))
  rw [diag_eq]
  refine ⟨?_,fun i hi ↦ hy i (by omega)⟩
  have h (i : ℕ) (hi : k ≤ i) : entry x i = 0 := by
    unfold entry;split
    · exact hx _ hi
    · rfl
  intro i hi
  change diffRow q m x i.val = 0
  cases hs : i.val with
  | zero => omega
  | succ j =>
    rw [diffRow,h (j+1) (by omega),h j (by omega),h (j+2) (by omega)];ring

theorem geo_mass (q : ℝ) (m k : ℕ) :
    mass k (profile q 0 m) = ∑ i ∈ Ico k (m+1), (q^i)^2 := by
  apply sum_congr rfl
  intro i hi
  rw [col,dif_pos (mem_Ico.mp hi).2]
  change (q^i)^2+(0*q^i)^2 = _
  ring

theorem diagonal_family (ha : 1 < a) (he : 0 < ε) (he' : ε ≤ 1/2) :
    let q := diagonal a
    let m := chainLength q ε
    let T := Quadratic.budget q ε
    ∃ d : ℕ, ∃ D : ValidFamily d m T (3*a) (3*1) (3*1) ε, D.p.snd = 0 := by
  intro q m T
  obtain ⟨hq,hu,_,_⟩ := diagonal_parameters ha
  obtain ⟨hm,hk,ht⟩ := Quadratic.hidden_tail hq hu he he'
  let p := profile q 0 m
  have hr : 0 < ‖p‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hh := congrArg (fun z : Pt (m+1) ↦ z.fst ⟨0,by omega⟩) hz
    change q^0 = (0:ℝ) at hh
    norm_num at hh
  have htail : 2*ε^2*‖p‖^2 < mass (2*T) p := by
    have hp := geo_mass q m 0
    rw [mass,Nat.Ico_zero_eq_range,energy] at hp
    rw [show ‖p‖^2 = _ from hp,geo_mass];exact ht
  let F := Q (Saddle.Hard.Quad.diag q m) (base m)
  have hg := diagonal_good ha m
  have hs : SaddleAt F p :=
    coord_saddle hg (by rw [diag_eq];exact (stationary_profiles hq hu hm).2)
  obtain ⟨H,hH,ho⟩ := radii hg ha.le le_rfl le_rfl (diag_flat ha m) p
  let η := q^m/(2*exp H)
  have hp : 0 < q := hq
  have hη : 0 < η := by unfold η;positivity
  have hgap : η^2*exp (2*H) < mass m p := by
    rw [geo_mass,show Ico m (m+1) = {m} by ext;simp,sum_singleton,two_mul H,exp_add]
    unfold η;field_simp;norm_num
  obtain ⟨A,hA,hc⟩ := ho η hη
  have hT : T ≤ m := by change 2*T ≤ m at hk;omega
  obtain ⟨d,hd,hf⟩ := finite_family (hr.trans hA) hH hη hT he he' (residual F) p hr htail
  exact ⟨d,⟨localize A H η (residual F),p,hr,hc d hd,
    fun u ↦ local_certificate hA hH hη hd hgap hs u,hd,hf⟩,PiLp.ext fun i ↦ zero_mul _⟩

theorem longer_log (ha : 4/3 ≤ a) (he : 0 < ε) (he' : ε ≤ 1/2) :
    √a*log (1/ε) ≤ 128*((Quadratic.budget (diagonal a) ε : ℝ)+1) := by
  obtain ⟨hq,hu,_,hl⟩ := diagonal_parameters (show 1 < a by linarith)
  have hs : 8/7 ≤ √a := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hh : √a/16 * (-log (diagonal a)) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ √a/16)).trans
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < √a-1)]
    linarith
  linarith only [Quadratic.budget_lower hq hu he he' hh]
end Sample
end Saddle.Hard
