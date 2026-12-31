import Saddle.VarianceTape

/-!
# Actual stopping time and output on the seed/sample space

The method reads its state, checks the stopping set and, if still running,
makes one transition. The first hit determines both the reported value and
the number of charged rounds before this hit. States after a hit are never
used. Measurability is proved for the entire execution, including the seed.
-/

noncomputable section
namespace Saddle.Variance.Method
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Classical

variable {S : Type*} [MeasurableSpace S] (M : Method S)

def tick (w : S × Tape) : S × Tape :=
  if w.1 ∈ M.paid then (M.update w.1 (w.2 0), fun k ↦ w.2 (k+1))
  else (M.advance w.1, w.2)

def charge (w : S × Tape) : ℕ := if w.1 ∈ M.paid then 1 else 0

def state : ℕ → S × Tape → S × Tape
  | 0, w => w
  | n+1, w => state n (M.tick w)

def tally : ℕ → S × Tape → ℕ
  | 0, _ => 0
  | n+1, w => tally n (M.tick w) + M.charge w

theorem measurable_tick : Measurable M.tick := by
  refine Measurable.ite (M.mp.preimage measurable_fst) ?_ ?_
  · exact (M.mu.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp
      measurable_snd))).prodMk (measurable_pi_lambda _ fun k ↦
        (measurable_pi_apply (k+1)).comp measurable_snd)
  · exact (M.mf.comp measurable_fst).prodMk measurable_snd

theorem measurable_charge : Measurable M.charge :=
  Measurable.ite (M.mp.preimage measurable_fst) measurable_const measurable_const

theorem measurable_state (n : ℕ) : Measurable (M.state n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact ih.comp M.measurable_tick

theorem measurable_tally (n : ℕ) : Measurable (M.tally n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp M.measurable_tick).add M.measurable_charge

def Terminates (w : S × Tape) : Prop := ∃ k, (M.state k w).1 ∈ M.halt

theorem measurable_terminates : MeasurableSet {w | M.Terminates w} := by
  unfold Terminates
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n ↦ M.mh.preimage (M.measurable_state n).fst

private theorem hit_or_fail (w : S × Tape) :
    ∃ k, (M.state k w).1 ∈ M.halt ∨ ¬M.Terminates w := by
  by_cases h : M.Terminates w
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  exact ⟨0, Or.inr h⟩

/-- First stopping decision. The value on a nonterminating path is set to zero. -/
def time (w : S × Tape) : ℕ := Nat.find (M.hit_or_fail w)

theorem measurable_time : Measurable M.time := by
  apply measurable_find (M.hit_or_fail)
  intro k
  exact (M.mh.preimage (M.measurable_state k).fst).union M.measurable_terminates.compl

/-- The actual number of Gaussian calls on the path through the first stop. -/
def sampleCount (w : S × Tape) : ℕ := M.tally (M.time w) w

/-- The scalar answer reported on the path at the first stop. -/
def estimate (w : S × Tape) : ℝ := M.answer (M.state (M.time w) w).1

theorem measurable_sampleCount : Measurable M.sampleCount := by
  have ht : Measurable (fun z : (S × Tape) × ℕ ↦ M.tally z.2 z.1) :=
    measurable_from_prod_countable_left (fun n ↦ M.measurable_tally n)
  exact ht.comp (measurable_id.prodMk M.measurable_time)

theorem measurable_estimate : Measurable M.estimate := by
  have ht : Measurable (fun z : (S × Tape) × ℕ ↦ M.state z.2 z.1) :=
    measurable_from_prod_countable_left (fun n ↦ M.measurable_state n)
  exact M.ma.comp (ht.comp (measurable_id.prodMk M.measurable_time)).fst

theorem first_stop {w : S × Tape} (h : M.Terminates w) :
    (M.state (M.time w) w).1 ∈ M.halt ∧ ∀ i < M.time w, (M.state i w).1 ∉ M.halt := by
  refine ⟨(Nat.find_spec (M.hit_or_fail w)).resolve_right (not_not.mpr h), ?_⟩
  exact fun _ hi hx ↦ Nat.find_min (M.hit_or_fail w) hi (Or.inl hx)

/-- Every horizon strictly beyond a first stop gives the same reported
payoff and exact number of charged calls. -/
theorem run_at_hit (pay : S → ℝ≥0∞) (fee timeout : ℝ≥0∞)
    {w : S × Tape} {k : ℕ} (hit : (M.state k w).1 ∈ M.halt)
    (prev : ∀ i < k, (M.state i w).1 ∉ M.halt) {n : ℕ} (hn : k < n) :
    M.run pay fee timeout n w = pay (M.state k w).1 + (M.tally k w : ℝ≥0∞) * fee := by
  induction k generalizing w n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [state] at hit
      simp only [run, state, tally, if_pos hit, Nat.cast_zero, zero_mul, add_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hs : w.1 ∉ M.halt := prev 0 (by omega)
      have hr := ih (w := M.tick w) hit (fun i hi ↦ prev (i+1) (by omega)) (n := n) (by omega)
      by_cases hp : w.1 ∈ M.paid
      · simp only [tick, if_pos hp] at hr
        simp only [state, tally, tick, charge, run, if_pos hp, if_neg hs, hr, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul, add_assoc]
      · simp only [tick, if_neg hp] at hr
        simp only [state, tally, tick, charge, run, if_neg hp, if_neg hs, hr, Nat.add_zero]

theorem run_mono (pay : S → ℝ≥0∞) (fee : ℝ≥0∞) (w : S × Tape) :
    Monotone fun n ↦ M.run pay fee 0 n w := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing w with
  | zero => exact zero_le
  | succ n ih =>
    simp only [run]
    split
    · exact le_rfl
    split
    · exact add_le_add_left (ih _) _
    exact ih _

theorem run_limit (pay : S → ℝ≥0∞) (fee : ℝ≥0∞) {w : S × Tape} (h : M.Terminates w) :
    (⨆ n, M.run pay fee 0 n w) =
      pay (M.state (M.time w) w).1 + (M.sampleCount w : ℝ≥0∞) * fee := by
  have hstop := M.first_stop h
  have hs (n : ℕ) (hn : M.time w < n) :=
    M.run_at_hit pay fee 0 hstop.1 hstop.2 hn
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    exact (M.run_mono pay fee w (Nat.le_max_left n (M.time w + 1))).trans
      (hs _ (Nat.lt_of_succ_le (Nat.le_max_right _ _))).le
  · exact (hs _ (Nat.lt_succ_self _)).ge.trans
      (le_iSup (fun n ↦ M.run pay fee 0 n w) (M.time w + 1))

end Saddle.Variance.Method
