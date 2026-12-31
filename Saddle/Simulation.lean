import Saddle.Chain
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Probability estimates for the two capped simulations

Conditional on the sampling and geometry estimates of the paper. We take as inputs the
conditional expectation inequality for each virtual query and projected output, or the
conditional recurrence for the unexplained fraction of a quadratic chain. We do not construct
the random embeddings, the Haar exposure process, or the transcript coupling here.
-/

noncomputable section
namespace Saddle.Simulation

open MeasureTheory Real Finset

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m T d k K : ℕ} {R R₀ η ε : ℝ}

private theorem good_probability {A B : Set Ω} (hA : μ.real A ≤ 1 / 100)
    (h : ∀ ω, ω ∉ A → ω ∈ B) : 99 / 100 ≤ μ.real B := by
  have hsub : Set.univ ⊆ A ∪ B := by
    intro ω _
    exact or_iff_not_imp_left.mpr (h ω)
  have hp := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le A B)
  rw [probReal_univ] at hp
  linarith

/-! ## Coordinate sampling without replacement -/

/-- Inclusion probability at a given prefix length. -/
def fraction (m d k : ℕ) : ℝ := ((m : ℝ) + 1 - k) / ((d : ℝ) - k)

def scale (m d T : ℕ) : ℝ := ((m : ℝ) + 1) / ((d : ℝ) - T)

theorem fraction_le (h : k ≤ T) (hd : T < d) :
    fraction m d k ≤ scale m d T := by
  have hk : (k : ℝ) ≤ T := by exact_mod_cast h
  have ht : (T : ℝ) < d := by exact_mod_cast hd
  exact div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)

/-- The random variable Y is the squared mass in hidden coordinates. V is the squared
norm of the virtual vector, which can be set to zero outside the cutoff ball. -/
structure SampleBound (μ : Measure Ω) (m d k : ℕ) (R : ℝ) (Y : Ω → ℝ) : Prop where
  integrable : Integrable Y μ
  nonneg : 0 ≤ᵐ[μ] Y
  conditional : ∃ (F : MeasurableSpace Ω) (V : Ω → ℝ), F ≤ mΩ ∧
    (∀ᵐ ω ∂μ, V ω ≤ R ^ 2) ∧ (∀ᵐ ω ∂μ, μ[Y | F] ω ≤ fraction m d k * V ω)

theorem SampleBound.expectation {Y : Ω → ℝ} (h : SampleBound μ m d k R Y)
    (hk : k ≤ T) (hT : T ≤ m + 1) (hd : T < d) :
    ∫ ω, Y ω ∂μ ≤ scale m d T * R ^ 2 := by
  obtain ⟨F, V, hF, hV, hY⟩ := h.conditional
  have hkm : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk.trans hT
  have hkd : (k : ℝ) < d := by exact_mod_cast hk.trans_lt hd
  have hf : 0 ≤ fraction m d k := div_nonneg (by linarith) (by linarith)
  rw [← integral_condExp (μ := μ) (f := Y) hF]
  calc
    _ ≤ ∫ _ : Ω, scale m d T * R ^ 2 ∂μ := by
      apply integral_mono_ae integrable_condExp (integrable_const _)
      filter_upwards [hV, hY] with ω hv hy
      exact hy.trans ((mul_le_mul_of_nonneg_left hv hf).trans
        (mul_le_mul_of_nonneg_right (fraction_le hk hd) (sq_nonneg _)))
    _ = _ := by simp

theorem SampleBound.markov {Y : Ω → ℝ} (h : SampleBound μ m d k R Y)
    (hk : k ≤ T) (hT : T ≤ m + 1) (hd : T < d) (hη : 0 < η) :
    μ.real {ω | η ^ 2 ≤ Y ω} ≤ scale m d T * R ^ 2 / η ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg h.nonneg h.integrable _).trans
    (h.expectation hk hT hd)

/-- We may discard the output even at equality with the threshold. -/
def bad (Q : Fin T → Ω → ℝ) (Y : Ω → ℝ) (η ε R : ℝ) : Set Ω :=
  (⋃ k, {ω | η ^ 2 ≤ Q k ω}) ∪ {ω | (ε * R / 4) ^ 2 ≤ Y ω}

def risk (m d T : ℕ) (R₀ η ε : ℝ) : ℝ :=
  scale m d T * (T * R₀ ^ 2 / η ^ 2 + 16 / ε ^ 2)

theorem union_bound {Q : Fin T → Ω → ℝ} {Y : Ω → ℝ}
    (hT : T ≤ m + 1) (hd : T < d) (hη : 0 < η) (hε : 0 < ε) (hR : 0 < R)
    (queries : ∀ k, SampleBound μ m d k.val R₀ (Q k))
    (output : SampleBound μ m d T R Y) :
    μ.real (bad Q Y η ε R) ≤ risk m d T R₀ η ε := by
  have hQ : μ.real (⋃ k, {ω | η ^ 2 ≤ Q k ω}) ≤
      T * (scale m d T * R₀ ^ 2 / η ^ 2) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _k : Fin T, scale m d T * R₀ ^ 2 / η ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ (queries k).markov k.isLt.le hT hd hη
      _ = _ := by simp
  have hY := output.markov le_rfl hT hd (show 0 < ε * R / 4 by positivity)
  have he : scale m d T * R ^ 2 / (ε * R / 4) ^ 2 = scale m d T * (16 / ε ^ 2) := by
    field_simp; norm_num
  rw [he] at hY
  unfold bad risk
  exact (measureReal_union_le _ _).trans ((add_le_add hQ hY).trans_eq (by ring))

/-- The selected dimension depends on the radii, parameters and budget only. -/
theorem finite_dimension (m T : ℕ) (R₀ η ε : ℝ) :
    ∃ d : ℕ, m + 1 ≤ d ∧ T < d ∧ risk m d T R₀ η ε ≤ 1 / 100 := by
  let A := T * R₀ ^ 2 / η ^ 2 + 16 / ε ^ 2
  obtain ⟨d, hd⟩ := exists_nat_gt
    (max (m : ℝ) (max (T : ℝ) (T + 100 * ((m : ℝ) + 1) * A)))
  obtain ⟨hm, ht, hu⟩ := (show (m : ℝ) < d ∧ (T : ℝ) < d ∧ T + 100 * ((m : ℝ) + 1) * A < d by
    simpa only [max_lt_iff] using hd)
  refine ⟨d, Nat.succ_le_of_lt (by exact_mod_cast hm), by exact_mod_cast ht, ?_⟩
  change ((m : ℝ) + 1) / ((d : ℝ) - T) * A ≤ 1 / 100
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  linarith

theorem tail_fraction (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) :
    2 * ε ^ 2 < 256 / 257 * (8 / 9 * √ε - ε ^ 8) := by
  linarith only [Saddle.Chain.tail_margin hε hhalf]

/-- Deduction from the tail fraction and the triangle inequality after projection. -/
theorem hidden_error {tail e Y : ℝ} (hR : 0 < R) (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (ht : 0 ≤ tail)
    (hlarge : 256 / 257 * (8 / 9 * √ε - ε ^ 8) * R ^ 2 ≤ tail ^ 2)
    (hY : Y < (ε * R / 4) ^ 2) (hgeom : tail ≤ e + √Y) :
    11 / 10 * (ε * R) < e := by
  have hsq := (mul_lt_mul_of_pos_right (tail_fraction hε hhalf)
    (show 0 < R ^ 2 by positivity)).trans_le hlarge
  have hgt : 27 / 20 * (ε * R) < tail := by
    rw [← sq_lt_sq₀ (by positivity) ht]
    linarith only [hsq, sq_nonneg (ε * R)]
  linarith only [hgt, hgeom, (Real.sqrt_lt' (by positivity : 0 < ε * R / 4)).mpr hY]

/-- The geometric implication is needed only for a transcript with every query safe. -/
theorem nonlinear_target {Q : Fin T → Ω → ℝ} {Y e : Ω → ℝ} {tail : ℝ}
    (hT : T ≤ m + 1) (hd : T < d) (hη : 0 < η) (hε : 0 < ε) (hhalf : ε ≤ 1 / 2)
    (hR : 0 < R) (hrisk : risk m d T R₀ η ε ≤ 1 / 100)
    (queries : ∀ k, SampleBound μ m d k.val R₀ (Q k))
    (output : SampleBound μ m d T R Y) (ht : 0 ≤ tail)
    (hlarge : 256 / 257 * (8 / 9 * √ε - ε ^ 8) * R ^ 2 ≤ tail ^ 2)
    (geometry : ∀ ω, (∀ k, Q k ω < η ^ 2) → tail ≤ e ω + √(Y ω)) :
    99 / 100 ≤ μ.real {ω | 11 / 10 * (ε * R) < e ω} := by
  refine good_probability ((union_bound hT hd hη hε hR queries output).trans hrisk) ?_
  intro ω hω
  have hq : ∀ k, Q k ω < η ^ 2 := fun k ↦ lt_of_not_ge fun h ↦
    hω (Or.inl (Set.mem_iUnion.mpr ⟨k, h⟩))
  exact hidden_error hR hε hhalf ht hlarge (lt_of_not_ge fun h ↦ hω (Or.inr h)) (geometry ω hq)

/-! ## The unexplained fraction of a quadratic chain -/

def retained (d j : ℕ) : ℝ := 1 - 1 / ((d : ℝ) - j)

theorem retained_nonneg {j : ℕ} (hj : j < d) : 0 ≤ retained d j := by
  have h : (j : ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hj
  unfold retained
  exact sub_nonneg.mpr (div_le_self (by norm_num) (by linarith))

/-- If the exposed subspace has dimension at most j, the conditional loss of an
unexplained fraction s is at most s / (d - j). -/
theorem retention_step {j r : ℕ} {s u : ℝ} (hj : j < d) (hr : r ≤ j) (hs : 0 ≤ s)
    (h : s - u ≤ s / ((d : ℝ) - r)) : s * retained d j ≤ u := by
  have hjd : (j : ℝ) < d := by exact_mod_cast hj
  have hrj : (r : ℝ) ≤ j := by exact_mod_cast hr
  have hu := h.trans (div_le_div₀ hs le_rfl (show 0 < (d : ℝ) - j by linarith) (by linarith))
  unfold retained
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
  linarith

theorem telescope (hd : K < d) :
    ∏ j ∈ range K, retained d j = 1 - (K : ℝ) / d := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hkd : (k : ℝ) < d := by exact_mod_cast (show k < d by omega)
    have hd0 : 0 < (d : ℝ) := by linarith
    have hpos : 0 < (d : ℝ) - k := by linarith
    rw [Finset.prod_range_succ, ih (by omega), retained, Nat.cast_succ]
    field_simp
    ring

/-- The exposure estimate is assumed conditionally on a record before the next position.
This is the only probabilistic input about how a quadratic chain is revealed. -/
structure Exposure (μ : Measure Ω) (d K : ℕ) (s : ℕ → Ω → ℝ) : Prop where
  integrable : ∀ j ≤ K, Integrable (s j) μ
  start : ∀ᵐ ω ∂μ, s 0 ω = 1
  terminal : ∀ᵐ ω ∂μ, s K ω ≤ 1
  conditional : ∀ j < K, ∃ F : MeasurableSpace Ω, F ≤ mΩ ∧
    ∀ᵐ ω ∂μ, s j ω * retained d j ≤ μ[s (j + 1) | F] ω

variable {s : ℕ → Ω → ℝ}

theorem Exposure.mean_step (h : Exposure μ d K s) {j : ℕ} (hj : j < K) :
    (∫ ω, s j ω ∂μ) * retained d j ≤ ∫ ω, s (j + 1) ω ∂μ := by
  have hint := (h.integrable j hj.le).mul_const (retained d j)
  obtain ⟨F, hF, bound⟩ := h.conditional j hj
  rw [← integral_mul_const, ← integral_condExp (μ := μ) (f := s (j + 1)) hF]
  exact integral_mono_ae hint integrable_condExp bound

theorem Exposure.mean (h : Exposure μ d K s) (hd : K < d) :
    1 - (K : ℝ) / d ≤ ∫ ω, s K ω ∂μ := by
  have aux (n : ℕ) (hn : n ≤ K) :
      ∏ j ∈ range n, retained d j ≤ ∫ ω, s n ω ∂μ := by
    induction n with
    | zero =>
      have he : (∫ ω, s 0 ω ∂μ) = ∫ _ : Ω, (1 : ℝ) ∂μ := integral_congr_ae h.start
      simp [he]
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (retained_nonneg (by omega))).trans
        (h.mean_step hn)
  rw [← telescope hd]
  exact aux K le_rfl

/-- The nonnegative variable 1 - s K is the squared projection of the hidden direction. -/
theorem Exposure.markov (h : Exposure μ d K s) (hK : 0 < K) (hd : 10000 * K ≤ d) :
    μ.real {ω | 1 / 100 ≤ 1 - s K ω} ≤ 1 / 100 := by
  have hkd : K < d := by omega
  have hp : (0 : ℝ) < d := by exact_mod_cast hK.trans hkd
  have hratio : (K : ℝ) / d ≤ 1 / 10000 := by
    have hu : (10000 : ℝ) * K ≤ d := by exact_mod_cast hd
    rw [div_le_iff₀ hp]
    linarith
  have hn : 0 ≤ᵐ[μ] (fun ω ↦ 1 - s K ω) := by
    filter_upwards [h.terminal] with ω hw
    exact sub_nonneg.mpr hw
  have hmark := mul_meas_ge_le_integral_of_nonneg hn
    ((integrable_const (1 : ℝ)).sub (h.integrable K le_rfl)) (1 / 100)
  rw [integral_sub (integrable_const _) (h.integrable K le_rfl), integral_const,
    probReal_univ, one_smul] at hmark
  linarith only [hmark, h.mean hkd, hratio]

/-- Transfer through the geometric projection bound for the squared tail energy A. -/
theorem quadratic_error {A : ℝ} {e : Ω → ℝ} (h : Exposure μ d K s)
    (hK : 0 < K) (hd : 10000 * K ≤ d) (hA : 0 ≤ A)
    (geometry : ∀ ω, s K ω * A ≤ e ω ^ 2) :
    99 / 100 ≤ μ.real {ω | 99 / 100 * A ≤ e ω ^ 2} := by
  refine good_probability (h.markov hK hd) ?_
  intro ω hω
  have hm : 99 / 100 ≤ s K ω := by
    change ¬1 / 100 ≤ 1 - s K ω at hω
    linarith
  exact (mul_le_mul_of_nonneg_right hm hA).trans (geometry ω)

/-- For a tail energy greater than twice the squared target radius, the quadratic
simulation supplies the same fixed-cap probability threshold as the nonlinear one. -/
theorem quadratic_target {A r : ℝ} {e : Ω → ℝ} (h : Exposure μ d K s)
    (hK : 0 < K) (hd : 10000 * K ≤ d) (hr : 0 ≤ r) (he : ∀ ω, 0 ≤ e ω)
    (hA : 2 * r ^ 2 < A) (geometry : ∀ ω, s K ω * A ≤ e ω ^ 2) :
    99 / 100 ≤ μ.real {ω | 11 / 10 * r < e ω} := by
  have ha : 0 ≤ A := by linarith [sq_nonneg r]
  refine (quadratic_error h hK hd ha geometry).trans (measureReal_mono ?_)
  intro ω hω
  change 99 / 100 * A ≤ e ω ^ 2 at hω
  change 11 / 10 * r < e ω
  rw [← sq_lt_sq₀ (by positivity) (he ω)]
  linarith only [hA, hω, sq_nonneg r]

end Saddle.Simulation
