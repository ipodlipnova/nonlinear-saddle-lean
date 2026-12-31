import Saddle.Rotation
noncomputable section
namespace Saddle.Hard.Rotation
open MeasureTheory Topology Filter
open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

variable (G) in
def base : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨Set.univ,isCompact_univ⟩,by change (interior (Set.univ:G → Prop)).Nonempty; simp⟩
variable (G) in
def haar : Measure G := Measure.haarMeasure (base G)

instance : IsProbabilityMeasure (haar G) := ⟨Measure.haarMeasure_self (K₀:=base G)⟩
instance : (haar G).IsMulLeftInvariant := by unfold haar;infer_instance

theorem swapAvg {f : G → G → ℝ≥0∞}
    (hm : Measurable (fun z : G × G ↦ f z.1 z.2)) :
    (∫⁻ x, ∫⁻ y, f x y ∂haar G ∂haar G) =
      ∫⁻ y, ∫⁻ x, f x y ∂haar G ∂haar G :=
  lintegral_lintegral_swap (f:=f) hm.aemeasurable

omit [SecondCountableTopology G] in
theorem turnL (g : G) {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (g*x) ∂haar G) = ∫⁻ x, f x ∂haar G :=
  (measurePreserving_mul_left _ g).lintegral_comp hf

theorem turnI {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x⁻¹ ∂haar G) = ∫⁻ x, f x ∂haar G := by
  have he := swapAvg (f:=fun x y ↦ f (x⁻¹*y))
    (hf.comp (measurable_fst.inv.mul measurable_snd))
  have hl (x : G) : (∫⁻ y, f (x⁻¹*y) ∂haar G) = ∫⁻ y, f y ∂haar G := turnL _ hf
  have hr (y : G) : (∫⁻ x, f (x⁻¹*y) ∂haar G) = ∫⁻ x, f x⁻¹ ∂haar G := by
    simpa only [mul_inv_rev,inv_inv] using
      turnL y⁻¹ (f:=fun x ↦ f x⁻¹) (hf.comp measurable_inv)
  simpa only [hl,hr,lintegral_const,measure_univ,mul_one] using he.symm

theorem turnR (g : G) {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (x*g) ∂haar G) = ∫⁻ x, f x ∂haar G := by
  have hh := turnL g⁻¹ (f:=fun x ↦ f x⁻¹) (hf.comp measurable_inv)
  rw [← turnI (f:=fun x ↦ f (x*g)) (hf.comp (measurable_id.mul measurable_const))]
  simpa only [mul_inv_rev,inv_inv,turnI hf] using hh

omit [SecondCountableTopology G] in
theorem by_avg {u : G → G} (hu : Measurable u)
    (h : ∀ f : G → ℝ≥0∞, Measurable f →
      (∫⁻ x, f (u x) ∂haar G) = ∫⁻ x, f x ∂haar G) :
    MeasurePreserving u (haar G) (haar G) := by
  refine ⟨hu,Measure.ext fun s hs ↦ ?_⟩
  have hf : Measurable (s.indicator (1:G → ℝ≥0∞)) := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,lintegral_map hf hu]
  exact h _ hf

end Saddle.Hard.Rotation
