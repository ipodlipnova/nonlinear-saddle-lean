import Saddle.TraceSimulate
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]
local instance FreeMultiMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance FreeMultiBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi
variable (P : Method Ω d) (j : Oracle.Id) (aux : Feed d)

def info (w : Instance (V d) (V d) A) : Feed d := ![fInfo w,gInfo w,GInfo w]
def known (A : Params) : Feed d :=
  ![fun z ↦ (quad A.μx z.fst,pair (A.μx • z.fst) 0),
    fun z ↦ (quad A.μy z.snd,pair 0 (A.μy • z.snd)),fun _ ↦ (0,0)]

theorem known_meas (A : Params) (i : Oracle.Id) : Measurable (known (d := d) A i) := by
  apply Continuous.measurable
  fin_cases i
  · change Continuous (fun z : Pt d ↦ (quad A.μx z.fst,pair (A.μx • z.fst) (0:V d)))
    unfold quad pair; fun_prop
  · change Continuous (fun z : Pt d ↦ (quad A.μy z.snd,pair (0:V d) (A.μy • z.snd)))
    unfold quad pair; fun_prop
  · exact continuous_const

variable {P j aux}
theorem fixed_f {w : Instance (V d) (V d) A} (hf : w.f = quad A.μx) :
    info w 0 = known A 0 := by
  funext z
  have hx : w.df z.fst = A.μx • z.fst := (w.grad_f z.fst).unique (hf.symm ▸ quad_grad _ _)
  change (w.f z.fst,pair (w.df z.fst) (0:V d)) = _
  rw [hf,hx]; rfl

theorem fixed_g {w : Instance (V d) (V d) A} (hg : w.g = quad A.μy) :
    info w 1 = known A 1 := by
  funext z
  have hy : w.dg z.snd = A.μy • z.snd := (w.grad_g z.snd).unique (hg.symm ▸ quad_grad _ _)
  change (w.g z.snd,pair (0:V d) (w.dg z.snd)) = _
  rw [hg,hy]; rfl

theorem fixed_G {w : Instance (V d) (V d) A} (h : ∀ x y, w.G x y = 0) :
    info w 2 = known A 2 := by
  funext z
  have hx := w.grad_x z.snd z.fst
  have hy := w.grad_y z.fst z.snd
  simp only [h,neg_zero] at hx hy
  have h₀ : HasGradientAt (fun _ : V d ↦ (0:ℝ)) 0 z.fst := by
    rw [hasGradientAt_iff_hasFDerivAt,map_zero]
    exact hasFDerivAt_const _ _
  have h₁ : HasGradientAt (fun _ : V d ↦ (0:ℝ)) 0 z.snd := by
    rw [hasGradientAt_iff_hasFDerivAt,map_zero]
    exact hasFDerivAt_const _ _
  change (w.G z.fst z.snd,pair (w.gx z.fst z.snd) (w.gy z.fst z.snd)) = _
  rw [h,hx.unique h₀,hy.unique h₁];rfl

omit [IsProbabilityMeasure σ] in
theorem meets_congr {f g : Ω → ℝ} {r : ℝ} (he : f =ᵐ[σ] g) (hf : Stopping.MeetsOne σ r f) :
    Stopping.MeetsOne σ r g := by
  have hh : {ω | f ω ≤ r} =ᵐ[σ] {ω | g ω ≤ r} :=
    he.mono fun ω h ↦ congrArg (fun x : ℝ ↦ x ≤ r) h
  rcases hf with h|h|h
  · left;rw [Measure.real,← measure_congr hh]; exact h
  · right;left
    exact (lintegral_congr_ae (he.mono fun ω h ↦ congrArg ENNReal.ofReal h.symm)).trans_le h
  · right;right
    exact (lintegral_congr_ae (he.mono fun ω h ↦ congrArg
      (fun z : ℝ ↦ ENNReal.ofReal (z^2)) h.symm)).trans_le h

/-- Actual cost and output need only agree with the finite execution almost surely.
No measurability assumptions on the null-set versions are used. -/
def Accuracy (P : Method Ω d) (σ : Measure Ω) (j : Oracle.Id) (o : Feed d)
    (N : Ω → ℕ) (Z : Ω → Pt d) (ρ : Pt d → ℝ) (r : ℝ) :=
  (∀ᵐ ω ∂σ, Finishes P j o (start ω) (N ω) (Z ω)) ∧ Stopping.MeetsOne σ r (fun ω ↦ ρ (Z ω))

omit [IsProbabilityMeasure σ] in
theorem accuracy {o : Feed d} (he : ∀ i, i ≠ j → o i = aux i)
    {N : Ω → ℕ} {Z : Ω → Pt d} {ρ : Pt d → ℝ} {r : ℝ}
    (h : Accuracy P σ j o N Z ρ r) : Criterion (single P j aux) σ (o j) ρ r := by
  have hm := h.1.mono fun ω hw ↦ simulation he hw
  refine ⟨hm.mono fun ω hw ↦ ⟨N ω,hw.1.1⟩,meets_congr ?_ h.2⟩
  filter_upwards [hm] with ω hw
  rw [Rules.index_unique hw.1,hw.2]

omit [IsProbabilityMeasure σ] in
theorem cost {o : Feed d} (he : ∀ i, i ≠ j → o i = aux i)
    {N : Ω → ℕ} {Z : Ω → Pt d} (h : ∀ᵐ ω ∂σ, Finishes P j o (start ω) (N ω) (Z ω)) :
    expected (single P j aux) σ (o j) = ∫⁻ ω, (N ω : ℝ≥0∞) ∂σ :=
  index_cost (h.mono fun _ hw ↦ (simulation he hw).1)

end Multi

end Saddle.Hard.Sample

