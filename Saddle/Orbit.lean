import Saddle.HaarBase
noncomputable section
namespace Saddle.Hard.Rotation
open MeasureTheory Topology Filter
open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

def Known {G Z : Type} [Group G] (s : G → G → Prop) (a : G → Z) : Prop :=
  ∀ x g, s x g → a (g*x) = a x

structure Project {G : Type} [Group G] [MeasurableSpace G] (s : G → Prop) where
  cut : G → G
  meas : Measurable cut
  mem : ∀ h, s (cut h)
  left : ∀ g, s g → ∀ h, cut (g*h) = g*cut h
  right : ∀ g, s g → ∀ h, cut (h*g) = cut h*g

structure Kernel {G : Type} [Group G] [MeasurableSpace G] (s : G → G → Prop) where
  r : ∀ x, Project (s x)
  meas : Measurable (fun z : G × G ↦ (r z.1).cut z.2)
  fixed : ∀ h, Known s (fun x ↦ (r x).cut h)

def Stable (s : G → G → Prop) : Prop :=
  ∀ a : G → G, Measurable a → Known s a → (∀ x, s x (a x)) →
    MeasurePreserving (fun x ↦ a x*x) (haar G) (haar G)

variable {s t : G → G → Prop} {a : G → G} {f : G → ℝ≥0∞}
omit [SecondCountableTopology G] in
theorem initial : Stable (G:=G) (fun _ _ ↦ True) := by
  intro a _ ha _
  have he (x : G) : a x = a 1 := by simpa using ha 1 x trivial
  simp only [he]
  exact measurePreserving_mul_left _ _

theorem averaging (P : Kernel s) (h : Stable s) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ g, f ((P.r x).cut g*x) ∂haar G ∂haar G) = ∫⁻ x, f x ∂haar G := by
  rw [swapAvg (f:=fun x g ↦ f ((P.r x).cut g*x))
    (hf.comp (P.meas.mul measurable_fst))]
  have hh (g : G) : (∫⁻ x, f ((P.r x).cut g*x) ∂haar G) = ∫⁻ x, f x ∂haar G :=
    (h _ (P.meas.comp measurable_prodMk_right) (P.fixed g) (fun x ↦ (P.r x).mem g)).lintegral_comp hf
  simp only [hh,lintegral_const,measure_univ,mul_one]

theorem doubleAvg (U : G → G → G) (hm : Measurable (Function.uncurry U))
    (hf : Measurable f)
    (h : ∀ u, (∫⁻ g, f (U g u) ∂haar G) = ∫⁻ g, f g ∂haar G) :
    (∫⁻ g, ∫⁻ u, f (U g u) ∂haar G ∂haar G) = ∫⁻ g, f g ∂haar G := by
  rw [swapAvg (f:=fun g u ↦ f (U g u)) (hf.comp hm)]
  simp only [h,lintegral_const,measure_univ,mul_one]

theorem preserve_step (P : Kernel s) (h : Stable s)
    (orbits : ∀ (a : G → G), Measurable a → Known t a → (∀ x, t x (a x)) →
      ∀ (f : G → ℝ≥0∞), Measurable f → ∀ x,
      (∫⁻ g, f (a ((P.r x).cut g*x)*((P.r x).cut g*x)) ∂haar G) =
        ∫⁻ g, f ((P.r x).cut g*x) ∂haar G) : Stable t := by
  intro a hm ha ht
  apply by_avg (u:=fun x ↦ a x*x) (hm.mul measurable_id)
  intro f hf
  rw [← averaging P h (f:=fun x ↦ f (a x*x)) (hf.comp (hm.mul measurable_id)),
    ← averaging P h hf]
  exact lintegral_congr (orbits a hm ha ht f hf)

end Saddle.Hard.Rotation
