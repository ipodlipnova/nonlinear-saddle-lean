import Saddle.Propagation

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Design
variable (D : Design)

def profile := height D.ρ D.r

theorem E_end (j : ℕ) (z : Seq) : D.E j z 0 = z (D.r*j) ∧
    D.E j z D.r = z (D.r*(j+1))/√D.ρ := by
  simp [E,extract,D.rp.ne]

theorem E_flat (j : ℕ) (i : ℕ) (hi : i < D.r) :
    diff D.r (D.E j D.profile) i = 0 := by
  unfold diff E profile
  rw [flat_block D.rp hi.le D.ρp,flat_block D.rp hi D.ρp,sub_self,mul_zero]

theorem S_ends (u : ℝ) (j : ℕ) :
    D.S u j D.profile 0 = u*D.A ∧ D.S u j D.profile D.r = u*D.A := by
  have hp := Real.sqrt_pos.mpr D.ρp
  simp only [S,Pi.smul_apply,smul_eq_mul,(D.E_end j D.profile).1,(D.E_end j D.profile).2]
  simp only [profile,height_node D.rp,amp,h,pow_succ]
  constructor <;> field_simp

theorem diff_scale (w : ℝ) (r i : ℕ) (z : Seq) :
    diff r (w • z) i = w * diff r z i := by
  simp only [diff,scaled,Pi.smul_apply,smul_eq_mul];split_ifs <;> ring

def outgoing (u v : ℝ) (z : Seq) (j : ℕ) :=
  D.link j * D.h j * (1+D.M/(v*D.A)*leftSlope (u*D.A)) * z (D.r*j)
def incoming (u v : ℝ) (z : Seq) (j : ℕ) :=
  edge D.n D.N j * D.h j / D.ρ * (-1+D.M/(v*D.A)*slope (u*D.A)) * z (D.r*j)

theorem profile_block {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (z : Seq) (j : ℕ) :
    D.fee u v j * B1 D.M D.r (D.S u j D.profile) (D.S v j D.profile) (D.S u j z) =
    D.outgoing u v z j + D.incoming u v z (j+1) := by
  have ha : 4 ≤ u*D.A := by nlinarith [D.Ap]
  have hb : 4 ≤ v*D.A := by nlinarith [D.Ap]
  have hf (i) (hi : i < D.r) : diff D.r (D.S u j D.profile) i = 0 := by
    rw [S,diff_scale,D.E_flat j i hi,mul_zero]
  rw [B1_flat ha hb (D.S_ends u j).1 (D.S_ends u j).2 (D.S_ends v j).1
    (D.S_ends v j).2 hf]
  have hr := Real.sqrt_pos.mpr D.ρp
  have hr' := D.ρp
  have hp : 0 < D.A := by linarith [D.Ap]
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  have hh : D.h (j+1) / D.ρ = D.h j / √D.ρ := by
    unfold h
    rw [pow_succ,div_eq_div_iff hr'.ne' hr.ne',mul_assoc,Real.mul_self_sqrt hr'.le]
  have hj : 0 < D.h j := pow_pos hr _
  rw [incoming, mul_div_assoc, hh]
  simp only [fee,outgoing,link,S,Pi.smul_apply,smul_eq_mul,
    (D.E_end j z).1,(D.E_end j z).2,amp]
  field_simp
  ring

theorem profile_critical {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (z : Seq) :
    D.d1 u v D.profile D.profile z = 0 := by
  have hn (j : ℕ) (hj : j ∈ range (D.N+1)) :
      D.coeff u v j*D.profile (D.r*j)*z (D.r*j) + D.outgoing u v z j +
        D.incoming u v z j = if j = 0 then (2+D.link 0)*z 0 else 0 := by
    have he := node_equation D.hn (Nat.le_of_lt_succ (mem_range.mp hj))
      (D.M/(v*D.A)) (leftSlope (u*D.A)) (slope (u*D.A))
    have hmul := congrArg (· * z (D.r*j)) he
    simp only [coeff,slopeCost,profile,height_node D.rp,outgoing,incoming,h,link,ρ]
    by_cases h0 : j = 0
    · subst j
      simp only [if_true,mul_zero] at hmul ⊢
      linarith only [hmul]
    · simp only [if_neg h0] at hmul ⊢
      linarith only [hmul]
  have hs := sum_congr (s₁ := range (D.N+1)) rfl hn
  rw [sum_add_distrib,sum_add_distrib,
    sum_range_succ (D.outgoing u v z),sum_range_succ' (D.incoming u v z)] at hs
  have hl : D.outgoing u v z D.N = 0 := by simp [outgoing,link,edge_terminal]
  have hr : D.incoming u v z 0 = 0 := by simp [incoming,edge]
  simp only [hl,hr,add_zero,sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true] at hs
  simp only [d1,dot_zero (D.E_flat _),sum_const_zero,add_zero,D.profile_block hu hv,
    sum_add_distrib]
  linarith only [hs]

end Design
end Saddle.Hard
