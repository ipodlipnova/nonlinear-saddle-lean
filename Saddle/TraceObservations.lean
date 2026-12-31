import Saddle.TraceClass
import Saddle.TraceCanonical
import Saddle.HistoryObjectives
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]
local instance TraceObsMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance TraceObsBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

theorem full_observable (w : Full (V d) (V d) B) : Measurable (fullInfo w) := by
  let f := fun z : Pt d ↦ (z.fst,z.snd)
  have hc : Continuous f := by unfold f;fun_prop
  have h₁ := w.joint_C1.continuous.comp hc
  have h₂ := (blocks_continuous w.lip_x).comp hc
  have h₃ := (blocks_continuous w.lip_y).comp hc
  have hp := Trace.cp (X := V d) (Y := V d)
  exact (h₁.prodMk (hp.comp (h₂.prodMk h₃))).measurable

theorem G_observable (w : Instance (V d) (V d) A) : Measurable (GInfo w) := by
  let f := fun z : Pt d ↦ (z.fst,z.snd)
  have hc : Continuous f := by unfold f;fun_prop
  have h₁ := w.joint_C1.continuous.comp hc
  have h₂ := (blocks_continuous w.lip_x).comp hc
  have h₃ := (blocks_continuous w.lip_y).comp hc
  have hp := Trace.cp (X := V d) (Y := V d)
  exact (h₁.prodMk (hp.comp (h₂.prodMk h₃))).measurable

theorem f_observable (w : Instance (V d) (V d) A) : Measurable (fInfo w) := by
  have hc : Continuous (fun z : Pt d ↦ z.fst) := by fun_prop
  have h₁ := (function_C1 w.grad_f w.lip_f).continuous.comp hc
  have h₂ := (single_continuous w.lip_f).comp hc
  exact (h₁.prodMk ((Trace.cp (X := V d) (Y := V d)).comp
    (h₂.prodMk (continuous_const (y := 0))))).measurable

theorem g_observable (w : Instance (V d) (V d) A) : Measurable (gInfo w) := by
  have hc : Continuous (fun z : Pt d ↦ z.snd) := by fun_prop
  have h₁ := (function_C1 w.grad_g w.lip_g).continuous.comp hc
  have h₂ := (single_continuous w.lip_g).comp hc
  exact (h₁.prodMk ((Trace.cp (X := V d) (Y := V d)).comp
    ((continuous_const (y := 0)).prodMk h₂))).measurable

theorem error_observable (A : Params) (r : Pt d) : Measurable (fun z ↦ distance A z r) := by
  apply Continuous.measurable
  unfold distance
  fun_prop

end Saddle.Hard.Sample

