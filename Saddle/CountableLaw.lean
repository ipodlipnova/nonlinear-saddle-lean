import Saddle.AffineDiff

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

namespace Sample
open MeasureTheory Saddle.Simulation Saddle.Resisting Saddle.Oracle
variable {d m k T : ℕ} {R R₀ η ε : ℝ}

open Set
variable {B : Shape} {w v : Full (V d) (V d) (tight B)}

theorem dense_test {f : Pt d → ℝ} (hn : ∃ z, f z ≠ 0)
    (hl : ∀ z u t, f (z+(t:ℝ) • (u-z)) = f z+t*(f u-f z)) :
    Dense {z | f z ≠ 0} := by
  obtain ⟨u,hu⟩ := hn
  refine dense_iff_inter_open.mpr ?_
  rintro U hU ⟨z,hz⟩
  by_cases he : f z = 0
  · have hh : Continuous (fun t : ℝ ↦ z+t • (u-z)) := by fun_prop
    have hm : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), z+t • (u-z) ∈ U :=
      mem_nhdsWithin_of_mem_nhds (hh.continuousAt (hU.mem_nhds (by simpa using hz)))
    obtain ⟨t,ht,ht'⟩ := (hm.and (show ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), t ≠ 0 from
      self_mem_nhdsWithin)).exists
    exact ⟨_,ht,by simp [hl,he,ht',hu]⟩
  exact ⟨z,hz,he⟩

theorem separating {I : Type} [Countable I]
    (W : I → Full (V d) (V d) (tight B)) (R : I → Pt d)
    (hs : ∀ i, StrictAt (tight B).params (W i).F (R i)) :
    ∃ z, ∀ i j, (W i).reply z = (W j).reply z → R i = R j := by
  have openDense (ij : I × I) : ∃ U : Set (Pt d), IsOpen U ∧ Dense U ∧
      ∀ z ∈ U, (W ij.1).reply z = (W ij.2).reply z → R ij.1 = R ij.2 := by
    by_cases hr : R ij.1 = R ij.2
    · exact ⟨univ,isOpen_univ,dense_univ,fun _ _ _ ↦ hr⟩
    obtain ⟨f,hf,hn,hl,he⟩ := one_test (hs ij.1) (hs ij.2) hr
    exact ⟨{z | f z ≠ 0},isOpen_ne_fun hf continuous_const,dense_test hn hl,
      fun z hz hh ↦ (hz (he z hh)).elim⟩
  choose U hU hd h using openDense
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen hU hd).nonempty
  exact ⟨z,fun i j ↦ h (i,j) z (mem_iInter.mp hz _)⟩

local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

/-- A fixed countable list of tight tasks in one dimension d can be solved
using one query, by a Borel lookup rule depending on that list. -/
theorem one_query {I : Type} [Countable I]
    (W : I → Full (V d) (V d) (tight B)) (R : I → Pt d)
    (hs : ∀ i, StrictAt (tight B).params (W i).F (R i)) :
    ∃ (z : Pt d) (dec : Pt d → Pt d), Measurable dec ∧ ∀ i, dec ((W i).reply z) = R i := by
  classical
  obtain ⟨z,hz⟩ := separating W R hs
  let a := fun i ↦ (W i).reply z
  let dec := fun y : Pt d ↦ if h : ∃ i, a i = y then R h.choose else 0
  refine ⟨z,dec,?_,?_⟩
  · apply measurable_of_measurable_on_compl_countable (Set.range a) (countable_range a)
    have he : (Set.range a)ᶜ.domRestrict dec = fun _ ↦ 0 := by
      funext y
      exact dif_neg (show ¬ ∃ i, a i = y.val from y.property)
    rw [he];exact measurable_const
  · intro i
    have hi : ∃ j, a j = (W i).reply z := ⟨i,rfl⟩
    rw [show dec ((W i).reply z) = R hi.choose from dif_pos hi]
    exact hz _ _ hi.choose_spec

end Sample
end Saddle.Hard
