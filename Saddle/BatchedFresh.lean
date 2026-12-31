import Saddle.Batched
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# From fresh independent seeds to the conditional noise contract

Joint measurability and a bound at each fixed input suffice. No assumption on
the size of an adaptive query is needed since we work with centered errors.
-/
noncomputable section
namespace Saddle.Noisy
open MeasureTheory ProbabilityTheory

variable {Ω D T E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mD : MeasurableSpace D]
  [mT : MeasurableSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Fubini with the seed in the conditioning identity, including integrability. -/
theorem conditional_fresh {q : Ω → D} {ξ : Ω → T} {f : D × T → E}
    (hq : Measurable q) (hξ : Measurable ξ) (hind : IndepFun q ξ μ)
    (hf : StronglyMeasurable f) (hi : Integrable f ((μ.map q).prod (μ.map ξ))) :
    Integrable (fun ω ↦ f (q ω, ξ ω)) μ ∧
    μ[fun ω ↦ f (q ω, ξ ω) | mD.comap q] =ᵐ[μ] fun ω ↦ ∫ t, f (q ω, t) ∂μ.map ξ := by
  have : IsProbabilityMeasure (μ.map q) := Measure.isProbabilityMeasure_map hq.aemeasurable
  have : IsProbabilityMeasure (μ.map ξ) := Measure.isProbabilityMeasure_map hξ.aemeasurable
  have he := hind.map_prod_eq_prod_map_map hq.aemeasurable hξ.aemeasurable
  have hfi : Integrable (fun ω ↦ f (q ω, ξ ω)) μ :=
    (show Integrable f (μ.map (fun ω ↦ (q ω, ξ ω))) by rw [he]; exact hi).comp_measurable
      (hq.prodMk hξ)
  have hg := hf.integral_prod_right' (ν := μ.map ξ)
  refine ⟨hfi, (ae_eq_condExp_of_forall_setIntegral_eq hq.comap_le hfi
    (fun _ _ _ ↦ (hi.integral_prod_left.comp_measurable hq).integrableOn) ?_
    (hg.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable).symm⟩
  rintro _ ⟨s, hs, rfl⟩ _
  have h1 := setIntegral_map (μ := μ) hs hg.aestronglyMeasurable hq.aemeasurable
  have h2 := setIntegral_map (μ := μ) (hs.prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set T)))
    hf.aestronglyMeasurable (hq.prodMk hξ).aemeasurable
  rw [he, setIntegral_prod f hi.integrableOn, Measure.restrict_univ] at h2
  have hp : (fun a ↦ (q a, ξ a)) ⁻¹' (s ×ˢ Set.univ) = q ⁻¹' s := by ext ω; simp
  rw [hp] at h2
  exact h1.symm.trans h2

theorem fresh_moments {q : Ω → D} {ξ : Ω → T} {f : D × T → E} {V : ℝ}
    (hq : Measurable q) (hξ : Measurable ξ) (hind : IndepFun q ξ μ)
    (hf : StronglyMeasurable f)
    (hi : ∀ x, Integrable (fun t ↦ ‖f (x, t)‖ ^ 2) (μ.map ξ))
    (hm : ∀ x, (∫ t, f (x, t) ∂μ.map ξ) = 0)
    (hv : ∀ x, (∫ t, ‖f (x, t)‖ ^ 2 ∂μ.map ξ) ≤ V) :
    let a := fun ω ↦ f (q ω, ξ ω)
    Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ ∧ μ[a | mD.comap q] =ᵐ[μ] 0 ∧
    ∀ᵐ ω ∂μ, (μ[fun ω ↦ ‖a ω‖ ^ 2 | mD.comap q]) ω ≤ V := by
  have : IsProbabilityMeasure (μ.map q) := Measure.isProbabilityMeasure_map hq.aemeasurable
  have : IsProbabilityMeasure (μ.map ξ) := Measure.isProbabilityMeasure_map hξ.aemeasurable
  have hs := hf.norm.fun_pow 2
  have hs' : Integrable (fun z ↦ ‖f z‖ ^ 2) ((μ.map q).prod (μ.map ξ)) := by
    refine (integrable_prod_iff hs.aestronglyMeasurable).mpr ⟨ae_of_all _ hi, ?_⟩
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    refine (integrable_const V).mono_nonneg
      (hs.integral_prod_right' (ν := μ.map ξ)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (ae_of_all _ hv)
  have hl := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hs'
  obtain ⟨hi', he⟩ := conditional_fresh hq hξ hind hs hs'
  obtain ⟨_, he'⟩ := conditional_fresh hq hξ hind hf (hl.integrable (by norm_num))
  refine ⟨hi', ?_, ?_⟩
  · filter_upwards [he'] with ω hω
    exact hω.trans (hm (q ω))
  · filter_upwards [he] with ω hω
    exact hω.le.trans (hv (q ω))

/-- A random query can be arbitrary on the past, without being bounded. -/
theorem conditional_moments {ξ : Ω → T} {f : Ω × T → E} {V : ℝ}
    (hsub : m ≤ mΩ) (hξ : Measurable[mΩ] ξ) (hind : Indep m (mT.comap ξ) μ)
    (hf : StronglyMeasurable[m.prod mT] f)
    (hi : ∀ x, Integrable (fun t ↦ ‖f (x, t)‖ ^ 2) (μ.map ξ))
    (hm : ∀ x, (∫ t, f (x, t) ∂μ.map ξ) = 0)
    (hv : ∀ x, (∫ t, ‖f (x, t)‖ ^ 2 ∂μ.map ξ) ≤ V) :
    let a := fun ω ↦ f (ω, ξ ω)
    Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ ∧ μ[a | m] =ᵐ[μ] 0 ∧
    ∀ᵐ ω ∂μ, (μ[fun ω ↦ ‖a ω‖ ^ 2 | m]) ω ≤ V := by
  have he : @IndepFun Ω Ω T mΩ m mT id ξ μ := by
    change Indep (m.comap id) (mT.comap ξ) μ
    rwa [MeasurableSpace.comap_id]
  have hid : @Measurable Ω Ω mΩ m id := Measurable.of_comap_le (by
    rw [MeasurableSpace.comap_id]; exact hsub)
  simpa only [MeasurableSpace.comap_id, id_eq] using
    fresh_moments (mD := m) (f := f) hid hξ he hf hi hm hv

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]
  {H : ℕ → MeasurableSpace Ω} {k M : ℕ} {V : ℝ} {g : X → X}
  {F : X × T → X} {seed : ℕ → ℕ → Ω → T}

/-- Construct the entire oracle contract from fresh sampling. All moment
conditions in the premises are pointwise in a deterministic query. -/
theorem Draws.of_fresh (hM : 0 < M) (hH : ∀ j ≤ k, H j ≤ mΩ)
    (hf : StronglyMeasurable F) (hg : StronglyMeasurable g)
    (hseed : ∀ j < k, ∃ ℋ : ℕ → MeasurableSpace Ω,
      H j ≤ ℋ 0 ∧ (∀ r < M, ℋ r ≤ ℋ (r + 1)) ∧ (∀ r ≤ M, ℋ r ≤ H (j + 1)) ∧
      ∀ r < M, Measurable[ℋ (r + 1)] (seed j r) ∧ Indep (ℋ r) (mT.comap (seed j r)) μ)
    (hi : ∀ j < k, ∀ r < M, ∀ x,
      Integrable (fun t ↦ ‖F (x, t) - g x‖ ^ 2) (μ.map (seed j r)))
    (hm : ∀ j < k, ∀ r < M, ∀ x, (∫ t, F (x, t) - g x ∂μ.map (seed j r)) = 0)
    (hv : ∀ j < k, ∀ r < M, ∀ x, (∫ t, ‖F (x, t) - g x‖ ^ 2 ∂μ.map (seed j r)) ≤ V) :
    Draws μ H k M V g (fun j r ω x ↦ F (x, seed j r ω)) := by
  refine ⟨hM, fun j hj ↦ ?_⟩
  obtain ⟨ℋ, h0, hl, hu, hs⟩ := hseed j hj
  refine ⟨ℋ, h0, hl, hu, fun x hx r hr ↦ ?_⟩
  have hx' : Measurable[ℋ r] x := by
    refine hx.measurable.mono (h0.trans ?_) le_rfl
    induction r with
    | zero => exact le_rfl
    | succ r ih => exact (ih (Nat.lt_of_succ_lt hr)).trans (hl r (Nat.lt_of_succ_lt hr))
  obtain ⟨hξ, hind⟩ := hs r hr
  have hx'' := hx'.mono (hl r hr) le_rfl
  have ha := hf.comp_measurable (hx''.prodMk hξ)
  have he := ha.sub (hg.comp_measurable hx'')
  have hf' : StronglyMeasurable[(ℋ r).prod mT]
      (fun z : Ω × T ↦ F (x z.1, z.2) - g (x z.1)) := by
    have hc : Measurable[(ℋ r).prod mT] (fun z : Ω × T ↦ x z.1) :=
      hx'.comp measurable_fst
    exact (hf.comp_measurable (hc.prodMk measurable_snd)).sub (hg.comp_measurable hc)
  exact ⟨ha, he, conditional_moments ((hu _ hr.le).trans (hH _ hj))
    (hξ.mono ((hu _ hr).trans (hH _ hj)) le_rfl) hind hf'
    (fun ω ↦ hi j hj r hr (x ω)) (fun ω ↦ hm j hj r hr (x ω))
    (fun ω ↦ hv j hj r hr (x ω))⟩

end Saddle.Noisy
