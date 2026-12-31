import Saddle.QuadraticGood

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Quad
open Saddle.Quadratic Saddle.Oracle Saddle.Resisting
variable {m : ℕ}


variable {a b c ε q : ℝ}

theorem geo (hq : 0 < q) (hu : q < 1) (he : 0 < ε) (he' : ε ≤ 1/2) (s : ℝ)
    (F : X (chainLength q ε) → X (chainLength q ε) → ℝ)
    (g h : X (chainLength q ε) → X (chainLength q ε) → X (chainLength q ε))
    (hf : Good a b c F g h)
    (hs : 0 < chainLength q ε → op g h (profile q s (chainLength q ε)) = 0)
    (hc : Resisting.Chain (op g h) (coordPrefix (chainLength q ε+1)) (Quadratic.budget q ε)) :
    Witness a b c ε (Quadratic.budget q ε) := by
  obtain ⟨hm,ht,heps⟩ := Quadratic.hidden_tail hq hu he he'
  refine ⟨_,F,g,h,profile q s _,(q^·),(fun i ↦ s*q^i),hf,hs hm,fun _ ↦ rfl,fun _ ↦ rfl,
    ht.trans (Nat.le_succ _),hc,?_⟩
  simp only [Tail,mul_pow,← mul_sum]
  linarith only [heps,mul_lt_mul_of_pos_left heps (show 0 < 1+s^2 by positivity)]

theorem bil (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1/2) :
    Witness 1 1 c ε (Quadratic.budget (bilinear c) ε) := by
  obtain ⟨hq,hu,hc',_⟩ := bilinear_parameters hc
  let q := bilinear c
  let W := skew q (chainLength q ε)
  have hj (i) : |W.j i| ≤ q/(1-q^2) := by
    obtain ⟨hn,hb,_⟩ := edge_bounds hq hu (chainLength q ε) i
    exact (abs_of_nonneg hn).le.trans hb
  have hd (i) : 0 ≤ W.d i ∧ W.d i ≤ 0 := ⟨le_rfl,le_rfl⟩
  refine geo hq hu he he' 1 (Q W W) (gradQ W) (gradQ W) ?_ ?_ ?_
  · simpa only [mul_zero,add_zero,← mul_div_assoc,q,hc'] using good rfl hd hd hj
  · intro hm;unfold W;rw [skew_eq];exact (stationary_profiles hq hu hm).1
  · unfold W;rw [skew_eq];exact skew_support _ _ _

theorem single (ha : 4 ≤ a) (he : 0 < ε) (he' : ε ≤ 1/2) :
    Witness a 1 0 ε (Quadratic.budget (diagonal a) ε) := by
  obtain ⟨hq,hu,ha',_⟩ := diagonal_parameters (show 1 < a by linarith)
  let q := diagonal a
  let W := diag q (chainLength q ε)
  let Z := base (chainLength q ε)
  have hd (i) : 0 ≤ W.d i ∧ W.d i ≤ q/(1-q)^2 :=
    (edge_bounds hq hu (chainLength q ε) i).2.2
  have hz (i) : 0 ≤ Z.d i ∧ Z.d i ≤ 0 := ⟨le_rfl,le_rfl⟩
  have hj (i) : |W.j i| ≤ 0 := abs_zero.le
  refine geo hq hu he he' 0 (Q W Z) (gradQ W) (gradQ Z) ?_ ?_ ?_
  · simpa only [mul_zero,add_zero,← mul_div_assoc,q,ha'] using good (W:=W) (Z:=Z) rfl hd hz hj
  · intro hm;unfold W Z;rw [diag_eq];exact (stationary_profiles hq hu hm).2
  · unfold W Z;rw [diag_eq];exact diff_support _ _ _

theorem unit (he : 0 < ε) (he' : ε ≤ 1/2) : Witness 1 1 0 ε 0 := by
  let W := diag 0 0
  let Z := base 0
  have hd (i) : 0 ≤ W.d i ∧ W.d i ≤ 0 := by simp [W,diag,u]
  have hz (i) : 0 ≤ Z.d i ∧ Z.d i ≤ 0 := ⟨le_rfl,le_rfl⟩
  have hj (i) : |W.j i| ≤ 0 := abs_zero.le
  refine ⟨1,Q W Z,gradQ W,gradQ Z,profile 0 0 0,(fun i ↦ (0:ℝ)^i),(fun i ↦ 0*0^i),
    ?_,?_,fun _ ↦ rfl,fun _ ↦ rfl,by decide,?_,?_⟩
  · simpa using good (W:=W) (Z:=Z) rfl hd hz hj
  · unfold W Z;rw [diag_eq]
    apply same_pair <;> apply PiLp.ext <;> intro i <;> rw [Fin.eq_zero i]
    · change diffRow 0 0 (profile 0 0 0).fst 0 = 0
      simp [diffRow,profile,entry,u]
    · exact zero_mul _
  · intro t ht;omega
  · norm_num [Tail]
    nlinarith
end Quad
end Saddle.Hard
