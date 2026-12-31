import Saddle.Tape

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}


open scoped ENNReal
local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩
variable {B : Shape} {X Ω : Type} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Ω → Tree (V d)} {w : X → Full (V d) (V d) B}

def capErr (u : Full (V d) (V d) B) (r : Pt d) (p : Tree (V d)) (t : ℕ) :=
  distance B.params (result (remaining p u t)) r

theorem distance_meas (A : Params) : Measurable (fun z : Pt d × Pt d ↦ distance A z.1 z.2) :=
  (distance_cont (d:=d) A).measurable

theorem meas_apply {F : Pt d × Pt d → ℝ} (hf : Measurable F)
    {u v : X → Pt d} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z ↦ F (u z, v z)) := hf.comp (hu.prodMk hv)

theorem dist_pair (A : Params) {u v : X → Pt d} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun z ↦ distance A (u z) (v z)) := by
  exact meas_apply (distance_meas (d:=d) A) hu hv

theorem output_meas (hp : BorelRules P)
    (hw : Measurable (fun z : X × Pt d ↦ (w z.1).reply z.2)) (t : ℕ) :
    Measurable (fun z : X × Ω ↦ result (remaining (P z.2) (w z.1) t)) := by
  simp only [← read_tape]
  exact (hp t).2.1.comp (measurable_snd.prodMk (seen hp hw t))

theorem finite_measurable (hp : BorelRules P)
    (hw : Measurable (fun z : X × Pt d ↦ (w z.1).reply z.2))
    {r : X → Pt d} (hr : Measurable r) (t : ℕ) :
    Measurable (fun z : X × Ω ↦ capErr (w z.1) (r z.1) (P z.2) t) := by
  unfold capErr
  exact dist_pair B.params (u:=fun z : X × Ω ↦ result (remaining (P z.2) (w z.1) t))
    (v:=fun z : X × Ω ↦ r z.1) (output_meas hp hw t) (hr.comp measurable_fst)

theorem error_measurable (hp : BorelRules P)
    (hw : Measurable (fun z : X × Pt d ↦ (w z.1).reply z.2))
    {r : X → Pt d} (hr : Measurable r) :
    Measurable (fun z : X × Ω ↦ err (w z.1) (r z.1) (P z.2)) := by
  apply measurable_of_tendsto_metrizable (finite_measurable hp hw hr)
  apply tendsto_pi_nhds.mpr
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (cost (w z.1) (P z.2))] with i hi
  exact ((trunc_result (T:=i) (w z.1) (P z.2) (r z.1)).trans (if_pos hi)).symm

theorem halt_iff (p : Tree (V d)) (u : Full (V d) (V d) B) (t : ℕ) :
    halted (remaining p u t) = true ↔ cost u p ≤ t := by
  have h := (replay p u t).2
  rw [← Nat.sub_eq_zero_iff_le]
  unfold cost
  rw [← h]
  cases remaining p u t <;> simp [Plan.total,halted]

theorem cost_measurable (hp : BorelRules P)
    (hw : Measurable (fun z : X × Pt d ↦ (w z.1).reply z.2)) :
    Measurable (fun z : X × Ω ↦ cost (w z.1) (P z.2)) := by
  have hu (t : ℕ) : MeasurableSet {z : X × Ω | cost (w z.1) (P z.2) ≤ t} := by
    simp only [← halt_iff, ← read_tape]
    exact measurableSet_eq_fun ((hp t).2.2.comp (measurable_snd.prodMk (seen hp hw t)))
      measurable_const
  apply measurable_to_countable'
  rintro (_|n)
  · simpa only [Nat.le_zero, Set.preimage,Set.mem_singleton_iff] using hu 0
  · convert (hu (n+1)).diff (hu n) using 1
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega

end Sample
end Saddle.Hard
