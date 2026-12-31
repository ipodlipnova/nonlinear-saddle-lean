import Saddle.VarianceGaussian

/-!
# Adaptive Gaussian methods, free computations and truncations

The initial state is sampled from an arbitrary fixed probability law. Both the
seed and all past observations can be stored in the state. At each step the
method can halt, perform any parameter-independent computation (including a
free oracle call), or take a fresh observation. A call to a full gradient of the
one-dimensional quadratic can be handled by adding the known deterministic
term in the transition function.

All expected values are nonnegative extended integrals. The expectations of
the count and the loss are defined by monotone truncation. For the loss, an
unfinished run contributes zero to the truncated integral.
-/

noncomputable section
namespace Saddle.Variance
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-- An adaptive strategy with arbitrary measurable memory. -/
structure Method (S : Type*) [MeasurableSpace S] where
  halt : Set S
  paid : Set S
  answer : S → ℝ
  advance : S → S
  update : S → ℝ → S
  mh : MeasurableSet halt
  mp : MeasurableSet paid
  ma : Measurable answer
  mf : Measurable advance
  mu : Measurable (Function.uncurry update)

namespace Method

variable {S : Type*} [MeasurableSpace S] (M : Method S)

open scoped Classical in
/-- Expected terminal payoff with a charge per paid observation and a finite
truncation penalty. A finite clock counts all rounds, including free rounds. -/
def trunc (β : ℝ) (v : ℝ≥0) (pay : S → ℝ≥0∞) (fee timeout : ℝ≥0∞) :
    ℕ → S → ℝ≥0∞
  | 0, _ => timeout
  | n + 1, s =>
    if s ∈ M.halt then pay s
    else if s ∈ M.paid then
      (∫⁻ x, trunc β v pay fee timeout n (M.update s x) ∂gaussianReal (-β) v) + fee
    else trunc β v pay fee timeout n (M.advance s)

theorem measurable_trunc (β : ℝ) (v : ℝ≥0) {pay : S → ℝ≥0∞} (hpay : Measurable pay)
    (fee timeout : ℝ≥0∞) (n : ℕ) : Measurable (M.trunc β v pay fee timeout n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [trunc]
    exact Measurable.ite M.mh hpay (Measurable.ite M.mp
      (((ih.comp M.mu).lintegral_prod_right').add measurable_const) (ih.comp M.mf))

theorem measurable_update (s : S) : Measurable (M.update s) :=
  M.mu.comp (measurable_const.prodMk measurable_id)

/-- Zero timeout payoff gives an increasing approximation to the total
expected nonnegative payoff, even for an unbounded stopping time. -/
theorem trunc_mono (β : ℝ) (v : ℝ≥0) (pay : S → ℝ≥0∞) (fee : ℝ≥0∞) :
    Monotone (M.trunc β v pay fee 0) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => intro s; exact zero_le
  | succ n ih =>
    intro s
    conv_lhs => rw [trunc]
    conv_rhs => rw [trunc]
    split
    · exact le_rfl
    split
    · exact add_le_add_left (lintegral_mono fun x ↦ ih (M.update s x)) _
    exact ih _

/-- Expected number of paid calls. -/
def calls (ρ : Measure S) (β : ℝ) (v : ℝ≥0) : ℝ≥0∞ :=
  ⨆ n, ∫⁻ s, M.trunc β v (fun _ ↦ 0) 1 0 n s ∂ρ

/-- Pointwise squared error in the original weighted metric. -/
def loss (μ β : ℝ) (s : S) : ℝ≥0∞ :=
  ENNReal.ofReal (μ * (M.answer s - β / μ) ^ 2)

theorem measurable_loss (μ β : ℝ) : Measurable (M.loss μ β) :=
  (measurable_const.mul ((M.ma.sub measurable_const).pow_const 2)).ennreal_ofReal

/-- Expected weighted squared error of the reported coordinate. -/
def risk (ρ : Measure S) (μ β : ℝ) (v : ℝ≥0) : ℝ≥0∞ :=
  ⨆ n, ∫⁻ s, M.trunc β v (M.loss μ β) 0 0 n s ∂ρ

/-- Probability of not having halted within the first n decisions. -/
def tail (ρ : Measure S) (β : ℝ) (v : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ s, M.trunc β v (fun _ ↦ 0) 0 1 n s ∂ρ

/-- Almost sure termination, expressed in terms of finite histories. -/
def Stops (ρ : Measure S) (β : ℝ) (v : ℝ≥0) : Prop :=
  Tendsto (M.tail ρ β v) atTop (𝓝 0)

/-- Loss plus a baseline, a timeout penalty and a price per paid observation. -/
def value (μ β : ℝ) (v : ℝ≥0) (d c : ℝ≥0∞) (n : ℕ) (s : S) : ℝ≥0∞ :=
  d + M.trunc β v (M.loss μ β) 0 0 n s +
    d * M.trunc β v (fun _ ↦ 0) 0 1 n s + c * M.trunc β v (fun _ ↦ 0) 1 0 n s

theorem measurable_value (μ β : ℝ) (v : ℝ≥0) (d c : ℝ≥0∞) (n : ℕ) :
    Measurable (M.value μ β v d c n) := by
  have t := M.measurable_trunc β v (pay := fun _ ↦ 0) measurable_const
  have r := M.measurable_trunc β v (M.measurable_loss μ β) 0 0 n
  exact ((measurable_const.add r).add (measurable_const.mul (t 0 1 n))).add
    (measurable_const.mul (t 1 0 n))

/-- Integrating the three components separately, including the case of
infinite conditional losses at exceptional histories. -/
theorem integral_value {Ω : Type*} [MeasurableSpace Ω] {f : Ω → S} (hf : Measurable f)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (μ β : ℝ) (v : ℝ≥0) (d c : ℝ≥0∞) (n : ℕ) :
    (∫⁻ s, M.value μ β v d c n (f s) ∂ρ) =
      d + (∫⁻ s, M.trunc β v (M.loss μ β) 0 0 n (f s) ∂ρ) +
      d * (∫⁻ s, M.trunc β v (fun _ ↦ 0) 0 1 n (f s) ∂ρ) +
      c * (∫⁻ s, M.trunc β v (fun _ ↦ 0) 1 0 n (f s) ∂ρ) := by
  have t (a b : ℝ≥0∞) : Measurable fun s ↦ M.trunc β v (fun _ ↦ 0) a b n (f s) :=
    (M.measurable_trunc β v measurable_const a b n).comp hf
  unfold value
  rw [lintegral_add_right _ (g := fun s ↦ c * M.trunc β v (fun _ ↦ 0) 1 0 n (f s))
      (measurable_const.mul (t 1 0)),
    lintegral_add_right _ (g := fun s ↦ d * M.trunc β v (fun _ ↦ 0) 0 1 n (f s))
      (measurable_const.mul (t 0 1)),
    lintegral_add_left (f := fun _ ↦ d) measurable_const, lintegral_const, measure_univ,
    mul_one, lintegral_const_mul d (t 0 1), lintegral_const_mul c (t 1 0)]

end Method
end Saddle.Variance
