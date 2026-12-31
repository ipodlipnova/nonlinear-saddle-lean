import Saddle.NoisyBatch
import Saddle.TraceState
import Saddle.Restart

/-!
# Appendix D.3: execution of one stage with stochastic responses

An update consumes the current state and the two sample averages. Its
correctness is uniform over all possible additive errors at the two queries.
-/

noncomputable section
namespace Saddle.Noisy
open MeasureTheory
open Saddle.Oracle.Trace

abbrev StepMap (X Y : Type) := Energy.State X Y × X × Y → Energy.State X Y

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Pointwise specification of one deterministic step given the two responses. -/
def IsStep (F : Problem X Y) (B : ℝ) (j : ℕ) (φ : StepMap X Y) : Prop :=
  let A := Energy.mass (j + 1)
  let i := (j + 1 : ℝ)
  ∀ (s : Energy.State X Y) (a : X) (b : Y),
    let ξ := Oracle.mixAt A i s.b s.u
    let h := Oracle.mixAt A i s.y s.v
    ∃ r d, Step F B A i s (φ (s, F.p.grad ξ + a, F.q.grad h + b)) h ξ r d a b

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The responses at outer iteration `j`, inner draw `r`, seed `ω`, query `x`. -/
abbrev Tape (Ω X : Type*) := ℕ → ℕ → Ω → X → X

/-- At each call the centered error is tested against the history up to that
draw, including the query. No batch accuracy or iterated error bound is assumed.
The subfields for the two players need not be the same. -/
structure Draws (μ : Measure Ω) (H : ℕ → MeasurableSpace Ω) (k M : ℕ) (v : ℝ)
    (g : X → X) (p : Tape Ω X) : Prop where
  positive : 0 < M
  observe : ∀ j < k, ∃ ℋ : ℕ → MeasurableSpace Ω,
    H j ≤ ℋ 0 ∧ (∀ r < M, ℋ r ≤ ℋ (r + 1)) ∧ (∀ r ≤ M, ℋ r ≤ H (j + 1)) ∧
    ∀ x : Ω → X, StronglyMeasurable[H j] x → ∀ r < M,
      let a := fun ω ↦ p j r ω (x ω)
      let e := fun ω ↦ a ω - g (x ω)
      StronglyMeasurable[ℋ (r + 1)] a ∧ StronglyMeasurable[ℋ (r + 1)] e ∧
      Integrable (fun ω ↦ ‖e ω‖ ^ 2) μ ∧ μ[e | ℋ r] =ᵐ[μ] 0 ∧
      ∀ᵐ ω ∂μ, (μ[fun ω ↦ ‖e ω‖ ^ 2 | ℋ r]) ω ≤ v

/-- Observed mean of the responses. No noise values are used by the algorithm. -/
def response (p : Tape Ω X) (j M : ℕ) (x : Ω → X) : Ω → X :=
  average M (fun r ω ↦ p j r ω (x ω))

variable {H : ℕ → MeasurableSpace Ω} {k M j : ℕ} {v : ℝ} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {g : X → X} {p : Tape Ω X} {x : Ω → X}

/-- The batch is revealed by the next step. Its centered error is already a
martingale difference with respect to the past at the outer step. -/
theorem Draws.reply [CompleteSpace X] (hp : Draws μ H k M v g p)
    (hH : H (j + 1) ≤ mΩ) (hj : j < k) (hx : StronglyMeasurable[H j] x) :
    StronglyMeasurable[H (j + 1)] (response p j M x) ∧
    Noise μ (H j) (fun ω ↦ response p j M x ω - g (x ω)) (v / M) := by
  obtain ⟨ℋ, h0, hmono, hu, hdraw⟩ := hp.observe j hj
  let e (r : ℕ) (ω : Ω) := p j r ω (x ω) - g (x ω)
  have he : Batch μ (H j) M e v := by
    refine ⟨hp.positive, ℋ, h0, hmono, fun r hr ↦ (hu r hr).trans hH, ?_⟩
    intro r hr
    obtain ⟨_, hmeas, hi, hmean, hvar⟩ := hdraw x hx r hr
    have hm := (hmeas.mono ((hu _ hr).trans hH)).aestronglyMeasurable (μ := μ)
    exact ⟨hmeas.aestronglyMeasurable, Noise.of_conditional
      ((hu r hr.le).trans hH) ((memLp_two_iff_integrable_sq_norm hm).mpr hi) hmean hvar⟩
  have hav : response p j M x = (fun ω ↦ g (x ω)) + average M e := by
    simpa only [e, response, add_sub_cancel] using average_response hp.positive (fun ω ↦ g (x ω)) e
  constructor
  · apply StronglyMeasurable.const_smul
    apply Finset.stronglyMeasurable_sum
    intro r hr
    have hr' := Finset.mem_range.mp hr
    exact (hdraw x hx r hr').1.mono (hu _ hr')
  · rw [hav]
    simp only [Pi.add_apply, add_sub_cancel_left]
    exact he.noise

/-- The first and second query are determined by the previous state. -/
def xQuery (j : ℕ) (s : Energy.State X Y) :=
  Oracle.mixAt (Energy.mass (j + 1)) (j + 1 : ℝ) s.b s.u

def yQuery (j : ℕ) (s : Energy.State X Y) :=
  Oracle.mixAt (Energy.mass (j + 1)) (j + 1 : ℝ) s.y s.v

/-- Actual iteration with no access to the exact gradients of the two objectives. -/
def iterate (φ : ℕ → StepMap X Y) (p : Tape Ω X) (q : Tape Ω Y) (M N : ℕ)
    (x₀ : Ω → X) (y₀ : Ω → Y) : ℕ → Ω → Energy.State X Y
  | 0 => fun ω ↦ ⟨x₀ ω, x₀ ω, y₀ ω, x₀ ω, y₀ ω⟩
  | j + 1 =>
    let z := iterate φ p q M N x₀ y₀ j
    fun ω ↦ φ j (z ω, response p j M (xQuery j ∘ z) ω, response q j N (yQuery j ∘ z) ω)

variable [CompleteSpace X] [CompleteSpace Y] {B vp vq : ℝ} {F : Problem X Y}
  {φ : ℕ → StepMap X Y} {q : Tape Ω Y} {N : ℕ} {x₀ : Ω → X} {y₀ : Ω → Y}

omit [CompleteSpace X] [CompleteSpace Y] in
theorem query_continuous (j : ℕ) :
    Continuous (xQuery j : Energy.State X Y → X) ∧
    Continuous (yQuery j : Energy.State X Y → Y) := by
  constructor
  · unfold xQuery Oracle.mixAt Oracle.mix0
    fun_prop
  · unfold yQuery Oracle.mixAt Oracle.mix0
    fun_prop

/-- Existence of an adapted execution satisfying all hypotheses of Lemma 5.3.
This also gives the terminal measurability needed for the next restart. -/
theorem execute (hp : Draws μ H k M vp F.p.grad p) (hq : Draws μ H k N vq F.q.grad q)
    (hH : ∀ j ≤ k, H j ≤ mΩ)
    (hφ : ∀ j < k, Continuous (φ j) ∧ IsStep F B j (φ j))
    (hx : StronglyMeasurable[H 0] x₀) (hy : StronglyMeasurable[H 0] y₀)
    (hi : Integrable (fun ω ↦ ‖x₀ ω - F.xs‖ ^ 2 + ‖y₀ ω - F.ys‖ ^ 2) μ) :
    let z := iterate φ p q M N x₀ y₀
    Run F μ B (vp / M) (vq / N) z k ∧
    ∀ j ≤ k, StronglyMeasurable[H j] (z j) := by
  intro z
  have had : ∀ j ≤ k, StronglyMeasurable[H j] (z j) := by
    intro j hj
    induction j with
    | zero =>
      have hc : Continuous (fun w : X × Y ↦
          (⟨w.1, w.1, w.2, w.1, w.2⟩ : Energy.State X Y)) := by fun_prop
      exact hc.comp_stronglyMeasurable (hx.prodMk hy)
    | succ j ih =>
      have hz := ih (Nat.le_of_succ_le hj)
      obtain ⟨ℋ, h0, _, hu, _⟩ := hp.observe j hj
      have hh := h0.trans (hu 0 (Nat.zero_le _))
      obtain ⟨cx, cy⟩ := query_continuous (X := X) (Y := Y) j
      have hp' := (hp.reply (hH _ hj) hj (cx.comp_stronglyMeasurable hz)).1
      have hq' := (hq.reply (hH _ hj) hj (cy.comp_stronglyMeasurable hz)).1
      exact (hφ _ hj).1.comp_stronglyMeasurable ((hz.mono hh).prodMk (hp'.prodMk hq'))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, had⟩
  · exact hi
  · exact ae_of_all _ fun _ ↦ ⟨rfl, rfl⟩
  · have hc : Continuous (errorSq F) := by unfold errorSq; fun_prop
    exact (hc.comp_stronglyMeasurable ((had k le_rfl).mono (hH k le_rfl))).aestronglyMeasurable
  intro j hj
  have hz := had j hj.le
  obtain ⟨cx, cy⟩ := query_continuous (X := X) (Y := Y) j
  have hpx := (hp.reply (hH _ hj) hj (cx.comp_stronglyMeasurable hz)).2
  have hqy := (hq.reply (hH _ hj) hj (cy.comp_stronglyMeasurable hz)).2
  have cu : Continuous (fun s : Energy.State X Y ↦ s.u - F.xs) := by fun_prop
  have cv : Continuous (fun s : Energy.State X Y ↦ s.v - F.ys) := by fun_prop
  refine ⟨H j, _, _, hH j hj.le, (cu.comp_stronglyMeasurable hz).aestronglyMeasurable,
    (cv.comp_stronglyMeasurable hz).aestronglyMeasurable, hpx, hqy, ?_⟩
  refine ae_of_all _ fun ω ↦ ?_
  let a := response p j M (xQuery j ∘ z j) ω
  let b := response q j N (yQuery j ∘ z j) ω
  have hs := (hφ j hj).2 (z j ω)
    (a - F.p.grad (xQuery j (z j ω))) (b - F.q.grad (yQuery j (z j ω)))
  simp only [xQuery, yQuery, add_sub_cancel] at hs
  obtain ⟨r, d, hstep⟩ := hs
  exact ⟨_, _, r, d, hstep⟩

end Saddle.Noisy
