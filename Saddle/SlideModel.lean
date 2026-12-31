import Saddle.SlidingBudget
import Saddle.HolderModel

/-!
# Parameters of stochastic recursive sliding

Use the single length scale `width` to express the model tolerance and the
noise parameter in Nguyen–Gasnikov (97). The argument `R` is the squared
radius and `V` is the variance. The level index starts at one.
-/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Real

/-- Single-level term in (95), with the zero-over-zero convention. -/
def k5 (L τ M V d R A : ℝ) (i : ℕ) :=
  ((2 : ℝ) ^ (2 * i - 1) * (L + τ) / A ^ 2 + (2 : ℝ) ^ (i - 1) * M / A) * R +
    d * A + V * A / (2 * τ)

def width (R A : ℝ) (i : ℕ) := (2 : ℝ) ^ i * √R / (A * √A)

def slope (p : TermData) (t : ℝ) := p.H / t ^ (1 - p.v)
def tolerance (p : TermData) (t : ℝ) :=
  (1 - p.v) / (2 * (1 + p.v)) * p.H * t ^ (1 + p.v)
def penalty (p : TermData) (t : ℝ) := √p.V / t

variable {R A M t : ℝ} {i : ℕ}

theorem width_pos (hr : 0 < R) (ha : 0 < A) (i : ℕ) : 0 < width R A i := by
  unfold width
  positivity

theorem slope_nn (p : TermData) (ht : 0 < t) : 0 ≤ slope p t :=
  div_nonneg p.hn (by positivity)

theorem tolerance_nn (p : TermData) (ht : 0 < t) : 0 ≤ tolerance p t := by
  have := p.vn
  have := p.hn
  have := sub_nonneg.mpr p.vu
  unfold tolerance
  positivity

theorem penalty_nn (p : TermData) (ht : 0 < t) : 0 ≤ penalty p t :=
  div_nonneg (sqrt_nonneg _) ht.le

theorem penalty_pos (p : TermData) (ht : 0 < t) (hv : 0 < p.V) : 0 < penalty p t :=
  div_pos (Real.sqrt_pos.mpr hv) ht

theorem active (p : TermData) (ht : 0 < t) (hm : 0 ≤ M) (h : 0 < p.H + M + p.V) :
    0 < slope p t + penalty p t + M := by
  have hs := slope_nn p ht
  have hn := penalty_nn p ht
  rcases p.hn.eq_or_lt with hh | hh
  · rcases p.var.eq_or_lt with hv | hv
    · linarith
    · linarith [penalty_pos p ht hv]
  · have : 0 < slope p t := div_pos hh (by positivity)
    linarith

end Saddle.Stochastic.Sliding
