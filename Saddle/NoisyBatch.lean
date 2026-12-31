import Saddle.NoisyRun

/-!
# Appendix D.3: averaging sequential oracle errors

Each observation is conditionally centered given everything known before
that draw. Independence between consecutive calls or between players is
unnecessary for this argument. The decision to query is made before the batch.
-/

noncomputable section
namespace Saddle.Noisy
open MeasureTheory
open scoped RealInnerProductSpace
open Saddle.Energy (State mass)

variable {Ω X Y : Type*} {m n : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a x : Ω → X} {v u : ℝ}

/-- Discard information from the conditioning history. -/
theorem Noise.forget (ha : Noise μ n a v) (hmn : m ≤ n) (hn : n ≤ mΩ) :
    Noise μ m a v := by
  refine ⟨ha.sq, ?_, ha.variance⟩
  apply (condExp_condExp_of_le hmn hn).symm.trans
  simpa only [condExp_zero] using condExp_congr_ae (m := m) ha.mean

/-- Adding a fresh centered draw to a predictable partial sum. -/
theorem Noise.append (hx : Noise μ m x u) (ha : Noise μ n a v)
    (hx' : AEStronglyMeasurable[n] x μ) (hmn : m ≤ n) (hn : n ≤ mΩ) :
    Noise μ m (x + a) (u + v) := by
  refine ⟨hx.sq.add ha.sq, ?_, ?_⟩
  · apply (condExp_add (hx.sq.integrable (by norm_num)) (ha.sq.integrable (by norm_num)) m).trans
    filter_upwards [hx.mean, (ha.forget hmn hn).mean] with ω hxω haω
    simp only [Pi.add_apply, hxω, haω, Pi.zero_apply, add_zero]
  · have hxi := (memLp_two_iff_integrable_sq_norm hx.sq.aestronglyMeasurable).mp hx.sq
    have hai := (memLp_two_iff_integrable_sq_norm ha.sq.aestronglyMeasurable).mp ha.sq
    obtain ⟨hxa, hzero⟩ := ha.test hn hx' hxi
    simp only [Pi.add_apply, norm_add_sq_real, real_inner_comm (a _) (x _)]
    rw [integral_add (hxi.fun_add (hxa.const_mul 2)) hai,
      integral_add hxi (hxa.const_mul 2), integral_const_mul, hzero, mul_zero, add_zero]
    exact add_le_add hx.variance ha.variance

/-- An arithmetic average of errors at a single outer iteration. -/
def average (M : ℕ) (e : ℕ → Ω → X) : Ω → X :=
  (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, e j

/-- A fixed-size group of observations, made after the outer history `m`.
The first draw may already know the other player's observations. -/
structure Batch (μ : Measure Ω) (m : MeasurableSpace Ω) (M : ℕ)
    (e : ℕ → Ω → X) (v : ℝ) : Prop where
  positive : 0 < M
  sequential : ∃ ℋ : ℕ → MeasurableSpace Ω, m ≤ ℋ 0 ∧
    (∀ j < M, ℋ j ≤ ℋ (j + 1)) ∧ (∀ j ≤ M, ℋ j ≤ mΩ) ∧
    ∀ j < M, AEStronglyMeasurable[ℋ (j + 1)] (e j) μ ∧ Noise (mΩ := mΩ) μ (ℋ j) (e j) v

variable {M : ℕ} {e : ℕ → Ω → X}

/-- Orthogonality of martingale differences gives a linear bound for the sum. -/
theorem Batch.total (h : Batch μ m M e v) :
    Noise μ m (∑ j ∈ Finset.range M, e j) ((M : ℝ) * v) := by
  obtain ⟨ℋ, h0, hmono, hle, herr⟩ := h.sequential
  suffices ∀ j ≤ M, m ≤ ℋ j ∧
      AEStronglyMeasurable[ℋ j] (∑ r ∈ Finset.range j, e r) μ ∧
      Noise μ m (∑ r ∈ Finset.range j, e r) ((j : ℝ) * v) from
    (this M le_rfl).2.2
  intro j hj
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    exact ⟨h0, aestronglyMeasurable_zero, MemLp.zero,
      by rw [condExp_zero], by simp⟩
  | succ j ih =>
    obtain ⟨hmj, hmeas, hsum⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨hobs, hnoise⟩ := herr j hj
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact ⟨hmj.trans (hmono j hj), (hmeas.mono (hmono j hj)).add hobs,
      hsum.append hnoise hmeas hmj (hle j (Nat.le_of_succ_le hj))⟩

/-- The arithmetic mean is centered conditionally on the outer history.
Its second moment is at most `v / M`. -/
theorem Batch.noise (h : Batch μ m M e v) : Noise μ m (average M e) (v / M) := by
  have hs := h.total
  unfold average
  refine ⟨hs.sq.const_smul _, ?_, ?_⟩
  · apply (condExp_smul _ _ _).trans
    filter_upwards [hs.mean] with ω hω
    simp only [Pi.smul_apply, hω, Pi.zero_apply, smul_zero]
  · have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr h.positive
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hs.variance (sq_nonneg _)).trans ?_
    exact le_of_eq (by field_simp)

omit mΩ [CompleteSpace X] in
/-- A batch of responses equals the fixed conditional mean plus the average
of the errors. This identity allows a random, history-dependent query. -/
theorem average_response (hM : 0 < M) (d : Ω → X) (e : ℕ → Ω → X) :
    average M (fun j ω ↦ d ω + e j ω) = d + average M e := by
  have hM' : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  change (M : ℝ)⁻¹ • (∑ j ∈ Finset.range M, (d + e j)) = _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_add, inv_smul_smul₀ hM']
  rfl

end Saddle.Noisy
