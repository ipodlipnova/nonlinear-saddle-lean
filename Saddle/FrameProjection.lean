import Saddle.HistoryObjectives

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Saddle.Hard.Axis
open scoped ENNReal
variable {B : Shape} {A : Params}
variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]

local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {P : Ω → Rules d} {O : X → Access d}

namespace Frame
variable {n K : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] {q : ℝ} {e : V n}

def leak (v : Fin K → V n) (e : V n) := ∑ i, ⟪v i,e⟫^2

theorem limit_leak (he : ‖e‖ = 1) {v : Fin K → V n} (hv : Orthonormal ℝ v) :
    leak v e ≤ 1 := by
  simpa only [leak,Real.norm_eq_abs,sq_abs,he,one_pow] using
    (Orthonormal.sum_inner_products_le (s:=Finset.univ) e hv)

theorem projection (he : ‖e‖ = 1) {v : Fin K → V n} (hv : Orthonormal ℝ v)
    (a : Fin K → ℝ) (t : ℝ) :
    (1-leak v e)*t^2 ≤ ‖(∑ i, a i • v i)-t • e‖^2 := by
  have hn := hv.inner_sum a a univ
  simp only [real_inner_self_eq_norm_sq,conj_trivial,← sq] at hn
  rw [norm_sub_sq_real,hn,real_inner_smul_right,sum_inner,norm_smul,he,mul_one,
    Real.norm_eq_abs,sq_abs,leak,sub_mul,one_mul,mul_sum,Finset.sum_mul]
  simp only [real_inner_smul_left]
  have h : 0 ≤ ∑ i, (a i-t*⟪v i,e⟫)^2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sub_sq, mul_pow, sum_add_distrib,sum_sub_distrib] at h
  have hh : (∑ i, 2*a i*(t*⟪v i,e⟫)) = 2*∑ i, t*(a i*⟪v i,e⟫) := by
    rw [mul_sum];apply sum_congr rfl;intro i _;ring
  have hh' : (∑ i, t^2*⟪v i,e⟫^2) = ∑ i, ⟪v i,e⟫^2*t^2 := by
    apply sum_congr rfl;intro i _;ring
  rw [hh,hh'] at h
  linarith only [h]

def layers (e : V n) (q : ℝ) (m T : ℕ) (u : ℕ → V n) :=
  ∑ i ∈ Ico (2*T) (m+1), ‖u i - (q^i) • e‖^2
def visible (v : Fin K → V n) (u : ℕ → V n) (m T : ℕ) :=
  ∀ i ∈ Ico (2*T) (m+1), ∃ a : Fin K → ℝ, u i = ∑ j, a j • v j

theorem tail (he : ‖e‖ = 1) {v : Fin K → V n} (hv : Orthonormal ℝ v)
    {u : ℕ → V n} (hu : visible v u m T) :
    (1-leak v e)*(∑ i ∈ Ico (2*T) (m+1), (q^i)^2) ≤ layers e q m T u := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨a,ha⟩ := hu i hi
  rw [ha]
  exact projection he hv a (q^i)

end Frame
end Sample
end Saddle.Hard
