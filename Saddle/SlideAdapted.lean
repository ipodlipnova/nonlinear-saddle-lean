import Saddle.SlideAlgorithm

/-!
# Adaptedness and execution of the depth-first sliding solver

An arbitrary stochastic source meeting the pre-call oracle contract produces
a bona fide recursive run. The inner solver may use all current samples,
but the next oracle call sees only the history preceding its own sample.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open MeasureTheory
variable {X Ω : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {F : ℕ → MeasurableSpace Ω} {source : Source Ω X}

theorem Pair.meas_op (p : Pair X) {f : MeasurableSpace Ω} {x : Ω → X}
    (hx : AEStronglyMeasurable[f] x μ) : AEStronglyMeasurable[f] (fun ω ↦ p.Q (x ω)) μ := by
  have hq : LipschitzWith ⟨p.M,p.hm⟩ p.Q := lipschitzWith_iff_norm_sub_le.mpr p.lip
  exact hq.continuous.comp_aestronglyMeasurable hx

theorem valid_iterate (hF : Monotone F) (hF' : ∀ t, F t ≤ mΩ)
    {j : ℕ} {p : Pair X} {ps : List (Pair X)} {child : Solver Ω X}
    (law : Law μ F source j p)
    (ih : Valid μ F ps (horizon ps) (work ps) child)
    {k : ℕ} (hk : k ≤ p.T) :
    Valid μ F (p::ps) k (k * (1+work ps))
      (fun n r b H o a W ↦ iterate source j p (work ps) child n r b H o a W k) := by
  intro n r b H o a W hr hb hH _ ho ha hw
  induction k with
  | zero =>
    rw [zero_mul, add_zero]
    exact ⟨Exec.start,hw,hw 0⟩
  | succ i prev =>
    let g := iterate source j p (work ps) child n r b H o a W i
    let V := g.1
    let m := g.2
    let t := n + i * (1+work ps)
    let s := r*alpha i
    let η := stepSize p r b i
    let f := fun ω ↦ shift r (alpha i) (o ω) (m ω)
    let q := fun ω ↦ aff s (f ω) (V ω 0)
    let A := fun ω ↦ a ω + source j t ω (q ω) + p.Q (V ω 0) - η • V ω 0
    let inner := child (t+1) s (b*w p.T) (H+η) f A (drop V)
    let y := inner.2
    have hg : Exec μ (p::ps) i r b H o a W V m ∧ Known μ (F t) V ∧
        AEStronglyMeasurable[F t] m μ := prev (by omega)
    obtain ⟨hprev,hv,hm⟩ := hg
    have hn : n ≤ t := Nat.le_add_right _ _
    have ht : F t ≤ F (t+1) := hF (Nat.le_succ _)
    have hf : AEStronglyMeasurable[F t] f μ :=
      ((hm.const_smul (1-alpha i)).const_smul r).add (ho.mono (hF hn))
    have hq : AEStronglyMeasurable[F t] q μ := ((hv 0).const_smul s).add hf
    obtain ⟨hgrad,hresp,hnoise⟩ := law.query t q hq
    have hA : AEStronglyMeasurable[F (t+1)] A μ :=
      ((((ha.mono (hF hn)).mono ht).add hresp).add ((p.meas_op (hv 0)).mono ht)).sub
        (((hv 0).mono ht).const_smul η)
    have hs : 0 < s := mul_pos hr (alpha_pos i)
    have hη : 0 < η := mul_pos hs (p.gain_pos hb)
    have hH' := add_pos_of_nonneg_of_pos hH hη
    obtain ⟨he,hD,hy⟩ := ih (t+1) s (b*w p.T) (H+η) f A (drop V) hs
      (mul_pos hb (w_pos p.hT)) hH'.le (fun _ ↦ hH') (hf.mono ht) hA
      (fun l ↦ (hv (l+1)).mono ht)
    let e := fun ω ↦ source j t ω (q ω) - p.g (q ω)
    have hd : Draw μ p (head V) q e :=
      ⟨⟨F t, hF' t, hv 0, hq,hgrad,hnoise⟩⟩
    have hpush : A = fun ω ↦ push p s η (f ω) (a ω) (V ω 0) (e ω) := by
      funext ω
      simp only [A,push,e,q,add_sub_cancel]
    have hsub : Exec μ ps (horizon ps) s (b*w p.T) (H+η) f
        (fun ω ↦ push p s η (f ω) (a ω) (V ω 0) (e ω)) (drop V) inner.1 y := by
      rw [← hpush]
      exact he
    have hc : n + (i+1)*(1+work ps) = t+1+work ps := by
      unfold t
      rw [Nat.succ_mul]
      omega
    rw [hc]
    have htf : F t ≤ F (t+1+work ps) := hF (by omega)
    have hx := (hv 0).mono htf
    refine ⟨Exec.step hk hprev hd hsub,?_,(hy.const_smul (alpha i)).add
      ((hm.mono htf).const_smul (1-alpha i))⟩
    intro l
    cases l with
    | zero => exact hy.add (((p.meas_op hx).sub (p.meas_op hy)).const_smul η⁻¹)
    | succ l => exact hD l

theorem valid_solve (hF : Monotone F) (hF' : ∀ t, F t ≤ mΩ)
    {ps : List (Pair X)} {j : ℕ} (h : Laws μ F source ps j) :
    Valid μ F ps (horizon ps) (work ps) (solve source ps j) := by
  induction ps generalizing j with
  | nil =>
    intro n r b H o a W _ _ _ hH _ ha hw
    exact ⟨Exec.leaf (hH rfl),hw,ha.const_smul _⟩
  | cons p ps ih =>
    rw [Laws] at h
    exact valid_iterate hF hF' h.1 (ih h.2) le_rfl

theorem slide_run (hF : Monotone F) (hF' : ∀ t, F t ≤ mΩ)
    {ps : List (Pair X)} (hp : ps ≠ []) (h : Laws μ F source ps 0)
    {n : ℕ} {x : Ω → X} (hx : AEStronglyMeasurable[F n] x μ) :
    Run μ ps x (slide source ps n x) ∧
    AEStronglyMeasurable[F (n+work ps)] (slide source ps n x) μ := by
  obtain ⟨he,_,hy⟩ := valid_solve hF hF' h n 1 1 0 0 0 (fun ω _ ↦ x ω)
    one_pos one_pos le_rfl (fun hnil ↦ (hp hnil).elim)
    aestronglyMeasurable_zero aestronglyMeasurable_zero (fun _ ↦ hx)
  exact ⟨⟨_,he⟩, hy⟩

variable [IsProbabilityMeasure μ]

/-- Constructor using the conditional rather than unconditional variance bound. -/
theorem law_of_conditional {p : Pair X} {j : ℕ} (hF' : ∀ t, F t ≤ mΩ)
    (h : ∀ (n : ℕ) (q : Ω → X), AEStronglyMeasurable[F n] q μ →
      let e := fun ω ↦ source j n ω (q ω) - p.g (q ω)
      AEStronglyMeasurable[F n] (fun ω ↦ p.g (q ω)) μ ∧
      AEStronglyMeasurable[F (n+1)] (fun ω ↦ source j n ω (q ω)) μ ∧
      MemLp e 2 μ ∧ μ[e | F n] =ᵐ[μ] 0 ∧
      ∀ᵐ ω ∂μ, (μ[fun ω ↦ ‖e ω‖^2 | F n]) ω ≤ p.V) : Law μ F source j p := by
  constructor
  intro n q hq
  obtain ⟨hg,hm,he,hc,hv⟩ := h n q hq
  exact ⟨hg,hm,Noisy.Noise.of_conditional (hF' n) he hc hv⟩

variable [CompleteSpace X]

/-- K.5 starting from the depth-first algorithm itself, allowing random initial
data and any initial clock. The output is adapted at the next unused clock. -/
theorem slide_rate (hF : Monotone F) (hF' : ∀ t, F t ≤ mΩ)
    {ps : List (Pair X)} (hp : ps ≠ []) (h : Laws μ F source ps 0)
    {n : ℕ} {x : Ω → X} (hx : AEStronglyMeasurable[F n] x μ)
    (u : X) (hi : MemLp x 2 μ) {R : ℝ} (hR : (∫ ω, ‖x ω-u‖^2 ∂μ) ≤ R) :
    let y := slide source ps n x
    AEStronglyMeasurable[F (n+work ps)] y μ ∧ MemLp y 2 μ ∧
    Integrable (fun ω ↦ weakGap ps u (y ω)) μ ∧
    (∫ ω, weakGap ps u (y ω) ∂μ) ≤ series 0 1 R ps := by
  obtain ⟨run,hy⟩ := slide_run hF hF' hp h hx
  exact ⟨hy,run.rate u hi hR⟩

end Saddle.Stochastic.Sliding
