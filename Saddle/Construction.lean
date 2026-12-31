import Saddle.Flat

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

/-! The exact chain, represented on sequences with only the first r*N+1 entries used.
u=θ,v=1 gives the x-section and u=1,v=θ the signed y-section. -/
structure Design where
  r : ℕ
  N : ℕ
  n : ℝ
  C : ℝ
  hr : 2 ≤ r
  hn : 16 ≤ n
  hc : Bounds C

namespace Design
variable (D : Design)

abbrev ρ := ratio D.n
def M := 100*D.C
def A := 100000 * D.n * D.M
def h (j : ℕ) := (√D.ρ)^j
def amp (j : ℕ) := D.A / D.h j
def link (j : ℕ) := edge D.n D.N (j+1)
def E (j : ℕ) (x : Seq) := extract D.ρ D.r x j
def S (u : ℝ) (j : ℕ) (x : Seq) := (u * D.amp j) • D.E j x
def fee (u v : ℝ) (j : ℕ) := D.link j / (u*v*D.amp j^2)
def slopeCost (u v : ℝ) (j : ℕ) :=
  correction D.n (D.M/(v*D.A)) (leftSlope (u*D.A)) (slope (u*D.A)) D.N j
def coeff (u v : ℝ) (j : ℕ) := 2-D.slopeCost u v j

def nodeTerm (u v : ℝ) (x : Seq) :=
  -(2+D.link 0)*x 0 + ∑ j ∈ range (D.N+1), (D.coeff u v j /2)*x (D.r*j)^2
def solo (u v : ℝ) (x : Seq) :=
  D.nodeTerm u v x + ∑ j ∈ range D.N, 1/2*diffEnergy D.r (D.E j x)
def obj (u v : ℝ) (x y : Seq) :=
  D.solo u v x - D.solo v u y +
    ∑ j ∈ range D.N, D.fee u v j * block D.M D.r (D.S u j x) (D.S v j y)
def d1 (u v : ℝ) (x y z : Seq) :=
  (-(2+D.link 0)*z 0 + ∑ j ∈ range (D.N+1), D.coeff u v j*x (D.r*j)*z (D.r*j)) +
    (∑ j ∈ range D.N, dotD D.r (D.E j x) (D.E j z)) +
    ∑ j ∈ range D.N, D.fee u v j * B1 D.M D.r (D.S u j x) (D.S v j y) (D.S u j z)
def d2 (u v : ℝ) (x y z : Seq) :=
  (∑ j ∈ range (D.N+1), D.coeff u v j*z (D.r*j)^2) +
    (∑ j ∈ range D.N, diffEnergy D.r (D.E j z)) +
    ∑ j ∈ range D.N, D.fee u v j * B2 D.M D.r (D.S u j x) (D.S v j y) (D.S u j z)

theorem rp : 0 < D.r := by have := D.hr; omega
theorem np : 0 < D.n := by linarith [D.hn]
theorem ρp : 0 < D.ρ := by linarith [(ratio_bounds D.hn).1]
theorem Mp : 1 ≤ D.M := by unfold M; linarith [D.hc.one]
theorem Ap : 4 ≤ D.A := by
  unfold A
  nlinarith [D.hn,D.Mp]
theorem amp_pos (j : ℕ) : 0 < D.amp j :=
  div_pos (by linarith [D.Ap]) (pow_pos (Real.sqrt_pos.mpr D.ρp) _)

theorem coeff_bounds {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (j : ℕ) :
    129/128 ≤ D.coeff u v j ∧ D.coeff u v j ≤ 2 := by
  have ha : 4 ≤ u*D.A := by nlinarith [D.Ap]
  have hp := left_range ha
  have hq := slope_bound ha
  have hn := D.np
  have hm := D.Mp
  have hv' : 0 < v := by linarith
  have hs : D.M/(v*D.A) ≤ 1/(100000*D.n) := by
    rw [div_le_div_iff₀ (mul_pos hv' (by linarith [D.Ap])) (by positivity)]
    rw [one_mul]
    exact (le_mul_of_one_le_left (show 0 ≤ D.A by linarith [D.Ap]) hv).trans'
      (le_of_eq (by unfold A;ring))
  have h := correction_bounds D.hn
    (div_nonneg (by linarith : 0 ≤ D.M) (by nlinarith [D.Ap])) hs hp.1 hp.2 hq.1 hq.2 D.N j
  unfold coeff slopeCost
  constructor <;> linarith

theorem swap (u v : ℝ) (x y : Seq) : D.obj v u y x = -D.obj u v x y := by
  have he : ∀ j, D.fee v u j * block D.M D.r (D.S v j y) (D.S u j x) =
      -(D.fee u v j * block D.M D.r (D.S u j x) (D.S v j y)) := by
    intro j
    rw [fee,fee,mul_comm v u,block_skew, mul_neg]
  simp only [obj,he,sum_neg_distrib];ring

theorem extract_line (j : ℕ) (x z : Seq) (t : ℝ) :
    D.E j (line x z t) = line (D.E j x) (D.E j z) t := by
  ext i
  simp only [E,extract,line];split <;> ring

theorem stretch_line (u : ℝ) (j : ℕ) (x z : Seq) (t : ℝ) :
    D.S u j (line x z t) = line (D.S u j x) (D.S u j z) t := by
  ext i
  simp [S,line,E,extract]
  split <;> ring

theorem objective_jet (u v : ℝ) (x y z : Seq) :
    Jet (fun t ↦ D.obj u v (line x z t) y) (D.d1 u v x y z) (D.d2 u v x y z) := by
  have hn (j : ℕ) :
      Jet (fun t ↦ (D.coeff u v j /2)*(line x z t (D.r*j))^2)
        (D.coeff u v j*x (D.r*j)*z (D.r*j)) (D.coeff u v j*z (D.r*j)^2) := by
    have hh := (Jet.affine (x (D.r*j)) (z (D.r*j))).sqr.scale (D.coeff u v j /2)
    simp only [zero_mul,add_zero,mul_zero] at hh
    convert! hh using 1 <;> ring
  have he (j : ℕ) : Jet (fun t ↦ 1/2 * diffEnergy D.r (D.E j (line x z t)))
      (dotD D.r (D.E j x) (D.E j z)) (diffEnergy D.r (D.E j z)) := by
    simp only [extract_line]
    convert! (diff_jet D.r (D.E j x) (D.E j z)).scale (1/2) using 1 <;> ring
  have hb (j : ℕ) : Jet (fun t ↦ D.fee u v j *
      block D.M D.r (D.S u j (line x z t)) (D.S v j y))
      (D.fee u v j * B1 D.M D.r (D.S u j x) (D.S v j y) (D.S u j z))
      (D.fee u v j * B2 D.M D.r (D.S u j x) (D.S v j y) (D.S u j z)) := by
    simp only [stretch_line]
    exact (block_jet _ _ _ _ _).scale _
  have hn' := Jet.sum (s := range (D.N+1)) (fun j _ ↦ hn j)
  have he' := Jet.sum (s := range D.N) (fun j _ ↦ he j)
  have hb' := Jet.sum (s := range D.N) (fun j _ ↦ hb j)
  have hh := (((((Jet.affine (x 0) (z 0)).scale (-(2+D.link 0))).add hn').add he').sub
    (Jet.const (D.solo v u y))).add hb'
  simpa only [mul_zero,zero_add,sub_zero] using! hh

end Design
end Saddle.Hard
