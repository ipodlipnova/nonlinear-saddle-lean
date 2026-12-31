import Saddle.SlideAlgorithm
import Saddle.SlidingBudgetTheorem

/-! # From individual component responses to sampled vectors on the product -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Holder MeasureTheory

variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def firstMap (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    X →ₗᵢ[ℝ] Energy.Pair X Y where
  toFun x := pair x 0
  map_add' x y := by apply same_pair <;> simp [pair]
  map_smul' t x := by apply same_pair <;> simp [pair]
  norm_map' x := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖x‖ ^ 2 + ‖(0:Y)‖ ^ 2) = _
    simp

def secondMap (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] :
    Y →ₗᵢ[ℝ] Energy.Pair X Y where
  toFun y := pair 0 y
  map_add' x y := by apply same_pair <;> simp [pair]
  map_smul' t y := by apply same_pair <;> simp [pair]
  norm_map' x := by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0:X)‖ ^ 2 + ‖x‖ ^ 2) = _
    simp

variable {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {V : ℝ} {e : Ω → X}
  {F : ℕ → MeasurableSpace Ω}

theorem map_noise [CompleteSpace X] [CompleteSpace Y] (T : X →ₗᵢ[ℝ] Y)
    (h : Noisy.Noise μ m e V) : Noisy.Noise μ m (T ∘ e) V := by
  refine ⟨T.toContinuousLinearMap.comp_memLp' h.sq, ?_, ?_⟩
  · have hc := T.toContinuousLinearMap.comp_condExp_comm
      (h.sq.integrable (by norm_num)) (m := m)
    refine hc.symm.trans ?_
    filter_upwards [h.mean] with ω hω
    simp only [Function.comp_apply, hω, Pi.zero_apply, map_zero]
  · simpa only [Function.comp_apply, T.norm_map] using h.variance

abbrev Stream (Ω X : Type) := ℕ → Ω → X → X

/-- Single-block responses in normalized coordinates. The gradients and all
error bounds in this interface are on the original block, not the product. -/
def Observed (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω)
    (a : Stream Ω X) (s : X → X) (V : ℝ) :=
  ∀ (n : ℕ) (u : Ω → X), AEStronglyMeasurable[F n] u μ →
    AEStronglyMeasurable[F n] (fun ω ↦ s (u ω)) μ ∧
    AEStronglyMeasurable[F (n+1)] (fun ω ↦ a n ω (u ω)) μ ∧
    Noisy.Noise μ (F n) (fun ω ↦ a n ω (u ω) - s (u ω)) V

variable {a : Stream Ω X} {b : Stream Ω Y} {p q : TermData}
  {f : Remainder X p} {g : Remainder Y q}
  [CompleteSpace X] [CompleteSpace Y]

theorem observe_first (h : Observed μ F a f.grad p.V) :
    Observed μ F (fun n ω z ↦ firstMap X Y (a n ω z.fst)) (left Y f).g p.V := by
  intro n u hu
  have hc : Continuous (fun z : Energy.Pair X Y ↦ z.fst) := by fun_prop
  obtain ⟨hg, hs, he⟩ := h n _ (hc.comp_aestronglyMeasurable hu)
  refine ⟨(firstMap X Y).continuous.comp_aestronglyMeasurable hg,
    (firstMap X Y).continuous.comp_aestronglyMeasurable hs, ?_⟩
  have hh := map_noise (firstMap X Y) he
  simp only [Function.comp_def, map_sub] at hh
  exact hh

theorem observe_second (h : Observed μ F b g.grad q.V) :
    Observed μ F (fun n ω z ↦ secondMap X Y (b n ω z.snd)) (right X g).g q.V := by
  intro n u hu
  have hc : Continuous (fun z : Energy.Pair X Y ↦ z.snd) := by fun_prop
  obtain ⟨hg, hs, he⟩ := h n _ (hc.comp_aestronglyMeasurable hu)
  refine ⟨(secondMap X Y).continuous.comp_aestronglyMeasurable hg,
    (secondMap X Y).continuous.comp_aestronglyMeasurable hs, ?_⟩
  have hh := map_noise (secondMap X Y) he
  simp only [Function.comp_def, map_sub] at hh
  exact hh

end Saddle.Stochastic.Sliding
