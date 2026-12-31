import Saddle.FrameProjection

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

/-- For each exposed direction, its copies under k symmetries of the
instance law are orthonormal at each sample. No independence is assumed. -/
structure Copies (μ : Measure X) (k : ℕ) (e : V n) (v : X → Fin K → V n) : Prop where
  unit : ‖e‖ = 1
  frame : ∀ x, Orthonormal ℝ (v x)
  obs : ∀ i, Measurable (fun x ↦ ⟪v x i,e⟫^2)
  moves : ∀ i, ∃ τ : Fin k → X → X, (∀ j, MeasurePreserving (τ j) μ μ) ∧
    ∀ x, Orthonormal ℝ (fun j ↦ v (τ j x) i)

variable {v : X → Fin K → V n}
theorem Copies.finite (h : Copies μ k e v) (i : Fin K) :
    Integrable (fun x ↦ ⟪v x i,e⟫^2) μ := by
  refine (integrable_const (1:ℝ)).mono' (h.obs i).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (single_le_sum (f:=fun a ↦ ⟪v x a,e⟫^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans
    (limit_leak h.unit (h.frame x))

theorem Copies.slot (h : Copies μ k e v) (i : Fin K) :
    (k:ℝ) * (∫ x, ⟪v x i,e⟫^2 ∂μ) ≤ 1 := by
  obtain ⟨τ,hτ,ho⟩ := h.moves i
  let f := fun x ↦ ⟪v x i,e⟫^2
  have hf : Measurable f := h.obs i
  have hi (j : Fin k) : Integrable (fun x ↦ f (τ j x)) μ :=
    ((hτ j).integrable_comp hf.aestronglyMeasurable).mpr (h.finite i)
  have he (j : Fin k) : (∫ x, f (τ j x) ∂μ) = ∫ x, f x ∂μ := by
    rw [← integral_map (hτ j).measurable.aemeasurable hf.aestronglyMeasurable,(hτ j).map_eq]
  have hu : (∫ x, ∑ j : Fin k, f (τ j x) ∂μ) ≤ ∫ _ : X, (1:ℝ) ∂μ :=
    integral_mono (integrable_finsetSum _ (fun j _ ↦ hi j)) (integrable_const _)
      (fun x ↦ limit_leak h.unit (ho x))
  rw [integral_finsetSum _ (fun j _ ↦ hi j)] at hu
  simpa only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,integral_const,
    probReal_univ,one_smul] using hu

theorem Copies.small (h : Copies μ k e v) (hk : 0 < k) (hm : 10000*K ≤ k) :
    μ.real {x | 1/100 ≤ leak (v x) e} ≤ 1/100 := by
  have hn : 0 ≤ᵐ[μ] (fun x ↦ leak (v x) e) :=
    Eventually.of_forall fun _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hi : Integrable (fun x ↦ leak (v x) e) μ :=
    integrable_finsetSum _ (fun i _ ↦ h.finite i)
  have hh := mul_meas_ge_le_integral_of_nonneg hn hi (1/100)
  have hmean : (k:ℝ) * (∫ x, leak (v x) e ∂μ) ≤ K := by
    unfold leak
    rw [integral_finsetSum _ (fun i _ ↦ h.finite i),mul_sum]
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ h.slot i)
  have hh' : 10000*(K:ℝ) ≤ k := by exact_mod_cast hm
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,hmean,hh']
end Frame
end Sample
end Saddle.Hard
