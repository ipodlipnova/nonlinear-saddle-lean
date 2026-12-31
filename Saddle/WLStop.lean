import Saddle.WLDilation

/-! A capped failure bound on one sphere implies an expected cost lower bound for
almost surely terminating methods. The rule and its seed law may depend on the radius. -/
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Resisting Saddle.Oracle Saddle.Simulation
open scoped ENNReal
variable {d T : ℕ} {B : Shape} {R ε : ℝ} {Ω X : Type}
  [MeasurableSpace Ω] [MeasurableSpace X] {σ : Measure Ω} [IsProbabilityMeasure σ]
  {P : Ω → Rules d}
local instance wlStopMS (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance wlStopBS (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩
variable {μ : Measure X}
def RadiusLaw.badUntil (D : RadiusLaw d T B ε R μ) (P : Ω → Rules d) :=
  {z : X × Ω | ∀ n : ℕ, n ≤ T → (P z.2).first (fullInfo (D.task z.1)) n →
    11/10 * (ε*R) <
    ‖(P z.2).out ((P z.2).logbook (fullInfo (D.task z.1)) n) - D.center z.1‖}

theorem RadiusLaw.event (D : RadiusLaw d T B ε R μ) (hp : JointRules P) :
    MeasurableSet (D.badUntil P) := by
  unfold badUntil
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun n ↦ MeasurableSet.iInter (fun hn ↦ ?_))
  have hr : Measurable (fun _ : X × Ω ↦ 11/10*(ε*R)) := measurable_const
  have hh := hp.first (O:=fun x ↦ fullInfo (D.task x)) D.obs n
  have hv := (hp _ Prod.snd _ measurable_snd
    (hp.books (O:=fun x ↦ fullInfo (D.task x)) D.obs n)).2.2
  have hu := measurableSet_lt hr (hv.sub (D.point.comp measurable_fst)).norm
  convert hh.compl.union hu using 1
  ext z
  exact imp_iff_not_or

variable [IsProbabilityMeasure μ]
theorem RadiusLaw.high (D : RadiusLaw d T B ε R μ) (hp : JointRules P) :
    99/100 ≤ (μ.prod σ).real (D.badUntil P) := by
  apply Stopping.product_lower (D.event hp)
  intro ω
  refine (D.bad (P ω) (hp.fixed ω)).trans (measureReal_mono ?_)
  intro x hx n hn hh
  simp only [Set.mem_ofPred_eq,Rules.predict_eq _ _ hh hn] at hx
  exact hx

theorem RadiusLaw.expected (D : RadiusLaw d T B ε R μ) (hR : 0 < R) (he : 0 < ε)
    (hp : JointRules P)
    (N : X → Ω → ℕ)
    (h : ∀ x, Succeeds P σ (fullInfo (D.task x)) (N x)
      (fun z ↦ ‖z - D.center x‖) (ε*R)) :
    ∃ x, ENNReal.ofReal (((T:ℝ)+1)/32) < ∫⁻ ω, (N x ω : ℝ≥0∞) ∂σ := by
  by_contra! hlow
  have hu : (μ.prod σ).real (D.badUntil P) ≤ 19/20+1/32 := by
    apply Stopping.product_upper (D.event hp) (by norm_num)
    intro x
    let A := {ω | 11/10 * (ε*R) <
      ‖(P ω).out ((P ω).logbook (fullInfo (D.task x)) (N x ω)) - D.center x‖}
    let C := {ω | T < N x ω}
    have h1 : σ.real A ≤ 19/20 :=
      le_of_not_gt fun h' ↦ Stopping.violates_all (mul_pos he hR)
        (h x).2.1 h' (h x).2.2.2
    have h2 : σ.real C ≤ 1/32 :=
      Stopping.overrun (measurableSet_lt measurable_const (h x).1) (hlow x)
    refine le_trans ?_ ((measureReal_union_le A C).trans (add_le_add h1 h2))
    apply ENNReal.toReal_mono (measure_ne_top σ _)
    apply measure_mono_ae
    filter_upwards [(h x).2.2.1] with ω hw
    intro hz
    rcases le_or_gt (N x ω) T with ht|ht
    · exact Or.inl (hz _ ht hw)
    · exact Or.inr ht
  linarith only [hu,D.high (σ:=σ) hp]

/-- Only instances with a saddle on the prescribed sphere are subject to the guarantee. -/
def AbsolutePrice (B : Shape) (R δ price : ℝ) :=
  ∃ d : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) [IsProbabilityMeasure σ]
    (P : Ω → Rules d) (N : Full (V d) (V d) B → Ω → ℕ), JointRules P →
    (∀ w r, SmoothPayoff w.F → SaddleAt w.F r → ‖r‖ = R →
      Succeeds P σ (fullInfo w) (N w) (fun z ↦ ‖z - r‖) δ) →
    ∃ w r, SmoothPayoff w.F ∧ SaddleAt w.F r ∧ ‖r‖ = R ∧
      ENNReal.ofReal price < ∫⁻ ω, (N w ω : ℝ≥0∞) ∂σ

theorem HasRadius.charge (h : HasRadius B ε T) (hR : 0 < R) (he : 0 < ε)
    {price : ℝ} (hb : price ≤ ((T:ℝ)+1)/32) : AbsolutePrice B R (ε*R) price := by
  obtain ⟨d,r,hr,X,m,μ,hμ,⟨D⟩⟩ := h
  have hD : Nonempty (RadiusLaw d T B ε R μ) := by
    have hh := Dilation.resize (div_pos hR hr) D
    rw [div_mul_cancel₀ _ hr.ne'] at hh
    exact ⟨hh⟩
  obtain ⟨E⟩ := hD
  refine ⟨d, ?_⟩
  intro Ω _ σ _ P N hp hg
  obtain ⟨x,hx⟩ := E.expected (σ := σ) hR he hp (fun x ↦ N (E.task x))
    (fun x ↦ hg _ _ (E.smooth x) (E.saddle x) (E.radius x))
  exact ⟨_,_,E.smooth x,E.saddle x,E.radius x,(ENNReal.ofReal_le_ofReal hb).trans_lt hx⟩

end Saddle.Hard.Sample
