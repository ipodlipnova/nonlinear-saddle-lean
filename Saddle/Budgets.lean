import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle weights, recursion depth and accounting

Scalar estimates in §§1, 3, 5 and 6. The cost induction is on finite call trees. A node records
the costs of all its residual levels, so the bound allows different weights at different steps
and does not charge a removed oracle for inactive levels.
-/

noncomputable section
namespace Saddle.Budgets

open Real Finset

def weight (P : ℝ) : ℝ := √(1 + P)

def coupling (s t X Y : ℝ) : ℝ := s * t + t * √X + s * √Y

def target (X Y c : ℝ) : ℝ := 1 + √(max X Y) + c + √(c * √(X * Y))

variable {X Y c s t P Q n B A : ℝ}

theorem weight_one (hP : 0 ≤ P) : 1 ≤ weight P :=
  Real.one_le_sqrt.mpr (by linarith)

theorem coupling_one (hs : 1 ≤ s) (ht : 1 ≤ t) : 1 ≤ coupling s t X Y := by
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := by linarith
  unfold coupling
  exact (one_le_mul_of_one_le_of_one_le hs ht).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

theorem swap (s t X Y : ℝ) : coupling t s Y X = coupling s t X Y := by
  unfold coupling
  ring

def chosenT (X Y c : ℝ) : ℝ := max 1 (max 1 c * √Y / target X Y c)

def chosenS (X Y c : ℝ) : ℝ := max 1 c / chosenT X Y c

/-- The specific choice of §1 works even when either diagonal bound vanishes. -/
theorem optimize (hX : 0 ≤ X) (_hY : 0 ≤ Y) (hc : 0 ≤ c) :
    1 ≤ chosenS X Y c ∧ 1 ≤ chosenT X Y c ∧
    chosenS X Y c * chosenT X Y c = max 1 c ∧
    coupling (chosenS X Y c) (chosenT X Y c) X Y ≤ 3 * target X Y c := by
  let K := target X Y c
  let C := max 1 c
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := by linarith
  have hK : 0 < K := by unfold K target; positivity
  have hCK : C ≤ K := by
    unfold C K target
    exact max_le (by linarith [sqrt_nonneg (max X Y), sqrt_nonneg (c * √(X * Y))])
      (by linarith [sqrt_nonneg (max X Y), sqrt_nonneg (c * √(X * Y))])
  have hD : √(max X Y) ≤ K := by
    unfold K target
    linarith [sqrt_nonneg (c * √(X * Y))]
  have hx : √X ≤ K := (sqrt_le_sqrt (le_max_left _ _)).trans hD
  have hy : √Y ≤ K := (sqrt_le_sqrt (le_max_right _ _)).trans hD
  have hprod : C * √(X * Y) ≤ K ^ 2 := by
    rcases le_total c 1 with h | h
    · rw [show C = 1 from max_eq_left h, one_mul, Real.sqrt_mul hX, sq]
      exact mul_le_mul hx hy (sqrt_nonneg _) hK.le
    · rw [show C = c from max_eq_right h, ← Real.sqrt_le_left hK.le]
      unfold K target
      linarith [sqrt_nonneg (max X Y)]
  let T := chosenT X Y c
  have ht : 1 ≤ T := le_max_left _ _
  have ht0 : 0 < T := by linarith
  have htC : T ≤ C := max_le hC ((div_le_iff₀ hK).mpr (mul_le_mul_of_nonneg_left hy hC0))
  have hs : 1 ≤ C / T := (le_div_iff₀ ht0).mpr (by simpa using htC)
  have hst := div_mul_cancel₀ C ht0.ne'
  have hsy : C / T * √Y ≤ K := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht0, mul_comm K]
    exact (div_le_iff₀ hK).mp (show C * √Y / K ≤ T from le_max_right _ _)
  have htx : T * √X ≤ K := by
    change max 1 (C * √Y / K) * √X ≤ K
    rw [max_mul_of_nonneg _ _ (sqrt_nonneg _), one_mul]
    refine max_le hx ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    rw [Real.sqrt_mul hX, sq] at hprod
    linarith only [hprod]
  refine ⟨hs, ht, hst, ?_⟩
  change C / T * T + T * √X + C / T * √Y ≤ 3 * K
  linarith only [hst, hCK, htx, hsy]

/-- These reverse estimates concern optimization of the weight, not oracle lower bounds. -/
theorem reverse_estimates (hX : 0 ≤ X) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s * t = max 1 c) :
    max 1 c + √(max X Y) ≤ coupling s t X Y ∧
    2 * √(max 1 c * √(X * Y)) ≤ t * √X + s * √Y ∧
    target X Y c ≤ 2 * coupling s t X Y := by
  have hx := mul_le_mul_of_nonneg_right ht (sqrt_nonneg X)
  have hy := mul_le_mul_of_nonneg_right hs (sqrt_nonneg Y)
  have htx : 0 ≤ t * √X := by linarith [sqrt_nonneg X]
  have hsy : 0 ≤ s * √Y := by linarith [sqrt_nonneg Y]
  have hD : √(max X Y) ≤ t * √X + s * √Y := by
    rcases le_total X Y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmix : √(max 1 c * √(X * Y)) ≤ (t * √X + s * √Y) / 2 := by
    rw [Real.sqrt_le_left (by positivity), ← hst, Real.sqrt_mul hX]
    linarith only [sq_nonneg (t * √X - s * √Y)]
  have hsmall := sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) c) (sqrt_nonneg (X * Y)))
  unfold target coupling
  exact ⟨by linarith, by linarith, by linarith [le_max_left (1 : ℝ) c, le_max_right (1 : ℝ) c]⟩

/-- Realizing a smaller product with componentwise caps. -/
theorem split_product {C : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hC : 1 ≤ C) (h : C ≤ s * t) :
    1 ≤ min s C ∧ 1 ≤ C / min s C ∧ min s C * (C / min s C) = C ∧
    min s C ≤ s ∧ C / min s C ≤ t := by
  have hmin := le_min hs hC
  have hp : 0 < min s C := by linarith
  refine ⟨hmin, (le_div_iff₀ hp).mpr ?_, mul_div_cancel₀ C hp.ne',
    min_le_left _ _, (div_le_iff₀ hp).mpr ?_⟩
  · simp
  · rcases le_total s C with hsc | hsc
    · rw [min_eq_left hsc, mul_comm]; exact h
    · rw [min_eq_right hsc]
      simpa using mul_le_mul_of_nonneg_right ht (show 0 ≤ C by linarith)

/-- Inactive terms do not constrain the step. -/
def limit (a : Bool) (t P : ℝ) : ℝ := if a then weight P else t

def stepSize (t P Q : ℝ) (a b : Bool) : ℝ := min t (min (limit a t P) (limit b t Q))

def remains (a : Bool) (n P : ℝ) : Bool := a && decide (n ^ 2 < 1 + P)

def flag (x : ℝ) : ℕ := if 1 < x then 1 else 0

def rank (s t : ℝ) (a b : Bool) : ℕ := flag s + flag t + a.toNat + b.toNat

theorem rank_le_four (s t : ℝ) (a b : Bool) : rank s t a b ≤ 4 := by
  cases a <;> cases b <;> simp [rank, flag] <;> split_ifs <;> decide

theorem rank_swap (s t : ℝ) (a b : Bool) : rank t s b a = rank s t a b := by
  unfold rank
  omega

theorem step_bounds (ht : 1 ≤ t) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (a b : Bool) :
    1 ≤ stepSize t P Q a b ∧ stepSize t P Q a b ≤ t ∧
    (a = true → stepSize t P Q a b ≤ weight P) ∧
    (b = true → stepSize t P Q a b ≤ weight Q) := by
  unfold stepSize
  refine ⟨le_min ht (le_min ?_ ?_), min_le_left _ _, ?_, ?_⟩
  · unfold limit; split <;> first | exact weight_one hP | exact ht
  · unfold limit; split <;> first | exact weight_one hQ | exact ht
  · rintro rfl
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rintro rfl
    exact (min_le_right _ _).trans (min_le_right _ _)

private theorem flag_mono {x y : ℝ} (h : x ≤ y) : flag x ≤ flag y := by
  unfold flag
  split_ifs <;> first | decide | linarith

private theorem remains_le (a : Bool) (n P : ℝ) : (remains a n P).toNat ≤ a.toNat := by
  cases a <;> simp [remains]
  cases decide (n ^ 2 < 1 + P) <;> decide

private theorem drops {a : Bool} (h : n = limit a t P) (hlt : n < t) (hP : 0 ≤ P) :
    (remains a n P).toNat < a.toNat := by
  cases a with
  | false => simp [limit] at h; linarith
  | true =>
    simp [limit, weight] at h
    simp [remains, h, Real.sq_sqrt (show 0 ≤ 1 + P by linarith)]

/-- Strict decrease also holds for a unit minimum and for ties. -/
theorem rank_drop {s' t' : ℝ} {a b : Bool} (ht : 1 < t) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hn : n = stepSize t P Q a b) (hs' : s' ≤ s) (ht' : t' ≤ t / n) :
    rank s' t' (remains a n P) (remains b n Q) < rank s t a b := by
  obtain ⟨h₁, h₂, _, _⟩ := step_bounds ht.le hP hQ a b
  rw [← hn] at h₁ h₂
  have hfs := flag_mono hs'
  have hft := flag_mono (ht'.trans (div_le_self (by linarith) h₁))
  have ha := remains_le a n P
  have hb := remains_le b n Q
  unfold rank
  rcases h₂.eq_or_lt with he | hl
  · rw [he, div_self (show t ≠ 0 by linarith)] at ht'
    have hd : flag t' < flag t := by simp [flag, ht, not_lt.mpr ht']
    omega
  · unfold stepSize at hn
    have hlim : n = min (limit a t P) (limit b t Q) := by
      rcases min_choice t (min (limit a t P) (limit b t Q)) with h | h
      · linarith
      · exact hn.trans h
    rcases min_choice (limit a t P) (limit b t Q) with h | h
    · have := drops (hlim.trans h) hl hP
      omega
    · have := drops (hlim.trans h) hl hQ
      omega

def steps (n : ℝ) : ℕ := ⌈4 * √(64 * n ^ 2)⌉₊

def triangular (i : ℕ) : ℝ := i * ((i : ℝ) + 1) / 2

theorem step_count (hn : 1 ≤ n) : 32 * n ≤ (steps n : ℝ) ∧ (steps n : ℝ) ≤ 33 * n := by
  have h : 0 ≤ n := by linarith
  have he : 4 * √(64 * n ^ 2) = 32 * n := by
    rw [show (64 : ℝ) * n ^ 2 = (8 * n) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  unfold steps
  rw [he]
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (show 0 ≤ 32 * n by positivity)]⟩

theorem last_step (hn : 1 ≤ n) : 8 * (64 * n ^ 2) ≤ triangular (steps n) := by
  unfold triangular
  have h := (step_count hn).1
  nlinarith [mul_self_le_mul_self (show 0 ≤ 32 * n by linarith) h]

theorem step_estimates {i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) (hik : i ≤ steps n) :
    0 < triangular i ∧ triangular i ≤ 561 * n ^ 2 ∧
    triangular i ≤ 9 * (64 * n ^ 2) ∧ ((i : ℝ) / triangular i) ^ 2 * triangular i ≤ 2 := by
  have hil : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hiu := (Nat.cast_le.mpr hik).trans (step_count hn).2
  have hA : 0 < triangular i := by unfold triangular; positivity
  have hA' : triangular i ≤ 561 * n ^ 2 := by
    unfold triangular
    nlinarith [mul_self_le_mul_self (Nat.cast_nonneg i) hiu]
  refine ⟨hA, hA', by nlinarith [sq_nonneg n], ?_⟩
  rw [div_pow, sq (triangular i), ← div_div, div_mul_cancel₀ _ hA.ne', div_le_iff₀ hA]
  unfold triangular
  nlinarith

theorem scales {α : ℝ} (hn : 1 ≤ n) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hX : 0 ≤ X)
    (hc : 0 ≤ c) (hA : A ≤ 9 * (64 * n ^ 2)) (hα : α ^ 2 * A ≤ 2) :
    α ^ 2 * A * P / (64 * n ^ 2) ≤ 2 * P / (64 * n ^ 2) ∧
    Q / (64 * n ^ 2) ≤ 2 * Q / (64 * n ^ 2) ∧
    A * (1 + X) / (64 * n ^ 2) ≤ 9 * (1 + X) ∧
    c * √A / (64 * n ^ 2) ≤ c / n := by
  have hn0 : 0 < n := by linarith
  have hB : 0 < 64 * n ^ 2 := by positivity
  have hs : √A ≤ 64 * n := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith [sq_nonneg n]
  refine ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα hP) hB.le,
    div_le_div_of_nonneg_right (by linarith) hB.le, (div_le_iff₀ hB).mpr ?_,
    (div_le_div_iff₀ hB hn0).mpr ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hA (show 0 ≤ 1 + X by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ c * n by positivity)]

/-- Use the reduced mixed bound to choose the new factors and decrease the rank. -/
theorem inner_factors {a b : Bool} {c' : ℝ} (hs : 1 ≤ s) (ht : 1 < t) (hst : s * t = c)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hn : n = stepSize t P Q a b) (hc' : c' ≤ c / n) :
    ∃ s' t' : ℝ, 1 ≤ s' ∧ 1 ≤ t' ∧ s' * t' = max 1 c' ∧ s' ≤ s ∧ t' ≤ t / n ∧
      rank s' t' (remains a n P) (remains b n Q) < rank s t a b := by
  obtain ⟨hl, hu, _, _⟩ := step_bounds ht.le hP hQ a b
  rw [← hn] at hl hu
  have ht' : 1 ≤ t / n := (le_div_iff₀ (by linarith : 0 < n)).mpr (by simpa using hu)
  have hc : max 1 c' ≤ s * (t / n) := by
    refine max_le (one_le_mul_of_one_le_of_one_le hs ht') ?_
    rw [← mul_div_assoc, hst]
    exact hc'
  obtain ⟨hl₁, hl₂, he, hu₁, hu₂⟩ := split_product hs ht' (le_max_left _ _) hc
  exact ⟨_, _, hl₁, hl₂, he, hu₁, hu₂, rank_drop ht hP hQ hn hu₁ hu₂⟩

private theorem scaled_weight {P' r : ℝ} (hn : 1 ≤ n) (hP : 0 ≤ P)
    (hw : n ≤ weight P) (hr : 0 ≤ r) (hp : P' ≤ r * (1 + P) / n ^ 2) :
    n * weight P' ≤ √(1 + r) * weight P := by
  have hn0 : 0 < n := by linarith
  have hn2 := (Real.le_sqrt hn0.le (show 0 ≤ 1 + P by positivity)).mp hw
  have hmul := (le_div_iff₀ (show 0 < n ^ 2 by positivity)).mp hp
  unfold weight
  rw [← Real.sqrt_mul (show 0 ≤ 1 + r by positivity), Real.le_sqrt
    (by positivity) (by positivity), mul_pow]
  rcases le_total 0 (1 + P') with h | h
  · rw [Real.sq_sqrt h]
    linarith only [hmul, hn2]
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    simp
    positivity

theorem function_cost {P' : ℝ} (hn : 1 ≤ n) (hP : 0 ≤ P) (hw : n ≤ weight P)
    (hp : P' ≤ 2 * P / (64 * n ^ 2)) :
    n * weight P' ≤ √(33 / 32) * weight P ∧ n * weight P' ≤ 5 * weight P := by
  have hn0 : 0 < n := by linarith
  have h : n * weight P' ≤ √(33 / 32) * weight P := by
    rw [show (33 / 32 : ℝ) = 1 + 1 / 32 by norm_num]
    apply scaled_weight hn hP hw (by norm_num)
    apply hp.trans
    field_simp
    linarith
  refine ⟨h, h.trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))⟩
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

private theorem sqrt_shift (hX : 0 ≤ X) : √(1 + X) ≤ 1 + √X := by
  rw [Real.sqrt_le_left (by positivity)]
  linarith [Real.sq_sqrt hX, sqrt_nonneg X]

theorem coupling_cost {s' t' X' : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (_hs₁ : 1 ≤ s') (ht₁ : 1 ≤ t') (hs' : s' ≤ s) (ht' : t' ≤ t / n)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hx : X' ≤ 9 * (1 + X)) :
    n * coupling s' t' X' ((1 + Y) / (64 * n ^ 2)) ≤
      s * t + 3 * t * √(1 + X) + s / 8 * √(1 + Y) ∧
    n * coupling s' t' X' ((1 + Y) / (64 * n ^ 2)) ≤ 5 * coupling s t X Y := by
  have hn0 : 0 < n := by linarith
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hnt : t' * n ≤ t := (le_div_iff₀ hn0).mp ht'
  have hst := mul_le_mul hs' hnt (by positivity) hs0
  have hx' : √X' ≤ 3 * √(1 + X) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have htx := mul_le_mul hnt hx' (sqrt_nonneg _) ht0
  have hy : n * √((1 + Y) / (64 * n ^ 2)) = √(1 + Y) / 8 := by
    rw [Real.sqrt_div (by positivity), show (64 : ℝ) * n ^ 2 = (8 * n) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp
  have hsy := mul_le_mul_of_nonneg_right hs' (sqrt_nonneg (1 + Y))
  have h : n * coupling s' t' X' ((1 + Y) / (64 * n ^ 2)) ≤
      s * t + 3 * t * √(1 + X) + s / 8 * √(1 + Y) := by
    unfold coupling
    linarith only [hst, htx, hsy, congrArg (fun z : ℝ ↦ s' * z) hy]
  refine ⟨h, h.trans ?_⟩
  unfold coupling
  linarith only [mul_le_mul_of_nonneg_left (sqrt_shift hX) ht0,
    mul_le_mul_of_nonneg_left (sqrt_shift hY) hs0,
    mul_le_mul_of_nonneg_left ht hs0, mul_le_mul_of_nonneg_right hs ht0,
    mul_nonneg ht0 (sqrt_nonneg X), mul_nonneg hs0 (sqrt_nonneg Y), hs0]

/-! ## The base constants -/

def H₁ : ℝ := 33
def H₂ : ℝ := 90000
def H₀ : ℝ := 12 * (2 * 79 * H₂ + 1)

theorem one_function (hP : 0 ≤ P) : (steps (weight P) : ℝ) ≤ H₁ * weight P :=
  (step_count (weight_one hP)).2

theorem two_functions (hP : 0 ≤ P) (hPQ : P ≤ Q) (hn : n = weight P) :
    n * weight ((1 + Q) / (64 * n ^ 2)) ≤ √(65 / 64) * weight Q ∧
    (steps n : ℝ) * (79 * H₁ * weight ((1 + Q) / (64 * n ^ 2)) + 1) ≤ H₂ * weight Q := by
  have hn₁ : 1 ≤ n := hn.symm ▸ weight_one hP
  have hQ : 0 ≤ Q := by linarith
  have hnQ : n ≤ weight Q := hn.le.trans (sqrt_le_sqrt (by linarith : 1 + P ≤ 1 + Q))
  have h : n * weight ((1 + Q) / (64 * n ^ 2)) ≤ √(65 / 64) * weight Q := by
    rw [show (65 / 64 : ℝ) = 1 + 1 / 64 by norm_num]
    apply scaled_weight hn₁ hQ hnQ (by norm_num)
    exact le_of_eq (by ring)
  have hc : 33 * (79 * H₁ + 1) * √(65 / 64) ≤ H₂ := by
    have hs : √(65 / 64 : ℝ) ≤ 51 / 50 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    unfold H₁ H₂
    linarith
  let w := weight ((1 + Q) / (64 * n ^ 2))
  have hw : 1 ≤ w := weight_one (by positivity)
  have hk := (step_count hn₁).2
  have hp : 0 < 79 * H₁ + 1 := by unfold H₁; norm_num
  refine ⟨h, ?_⟩
  calc
    _ ≤ (33 * n) * ((79 * H₁ + 1) * w) :=
      mul_le_mul hk (by change 79 * H₁ * w + 1 ≤ _; linarith) (by unfold H₁; positivity)
        (by positivity)
    _ = 33 * (79 * H₁ + 1) * (n * w) := by ring
    _ ≤ 33 * (79 * H₁ + 1) * (√(65 / 64) * weight Q) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ H₂ * weight Q := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)

theorem section_weights (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    weight (X / 9) ≤ weight X ∧
    weight (X / 9) + weight (Y / 9) ≤ 2 * coupling 1 1 X Y := by
  have h (x : ℝ) (hx : 0 ≤ x) : weight (x / 9) ≤ weight x :=
    sqrt_le_sqrt (by linarith : 1 + x / 9 ≤ 1 + x)
  refine ⟨h X hX, ?_⟩
  unfold coupling
  linarith [(h X hX).trans (sqrt_shift hX), (h Y hY).trans (sqrt_shift hY),
    sqrt_nonneg X, sqrt_nonneg Y]

theorem corrections {W w : ℝ} (hW : 1 ≤ W) (hw : w ≤ 2 * W) :
    12 * (79 * H₂ * w + 1) ≤ H₀ * W := by
  unfold H₀ H₂
  linarith

/-! ## Induction over the calls made to one fixed oracle -/

def factor (d : ℕ) : ℝ := 13200 ^ d * H₀

theorem factor_one (d : ℕ) : 1 ≤ factor d := by
  unfold factor
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by unfold H₀ H₂; norm_num)

theorem factor_mono : Monotone factor := by
  intro i j h
  unfold factor
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h)
    (by unfold H₀ H₂; positivity)

theorem factor_succ (d : ℕ) : factor (d + 1) = 13200 * factor d := by
  unfold factor
  rw [pow_succ]
  ring

/-- Each row lists exactly the active levels of that residual subproblem. There are thirteen
contractions per active level, one call at replacement and one for the outer update. -/
inductive Calls : ℕ → ℝ → ℝ → Prop where
  | base {d : ℕ} {W w N : ℝ} (hW : 1 ≤ W) (hw : w ≤ 2 * W)
      (cost : N ≤ 12 * (79 * H₂ * w + 1)) : Calls d W N
  | direct {d : ℕ} {W n N : ℝ} (hn : 1 ≤ n) (hw : n ≤ W)
      (cost : N ≤ steps n) : Calls d W N
  | nested {d : ℕ} {W n N : ℝ} (w : ℕ → ℝ) (J : ℕ → ℕ)
      (u M : ℕ → ℕ → ℝ) (r : ℕ → ℕ → ℕ)
      (hn : 1 ≤ n) (hW : 1 ≤ W)
      (hw : ∀ i ∈ range (steps n), 1 ≤ w i ∧ n * w i ≤ 5 * W)
      (hu : ∀ i ∈ range (steps n), ∑ j ∈ range (J i), u i j ≤ 6 * w i)
      (hr : ∀ i ∈ range (steps n), ∀ j ∈ range (J i), r i j ≤ d)
      (sub : ∀ i ∈ range (steps n), ∀ j ∈ range (J i), Calls (r i j) (u i j) (M i j))
      (cost : N ≤ ∑ i ∈ range (steps n), (13 * (∑ j ∈ range (J i), M i j) + 1 + 1)) :
      Calls (d + 1) W N

theorem Calls.one {d : ℕ} {W N : ℝ} (h : Calls d W N) : 1 ≤ W := by
  cases h with
  | base hW _ _ => exact hW
  | direct hn hw _ => exact hn.trans hw
  | nested _ _ _ _ _ _ hW _ _ _ _ _ => exact hW

private theorem update_cost {k : ℕ} {W H : ℝ} {M : ℕ → ℝ} (hH : 1 ≤ H)
    (hn : 1 ≤ n) (hW : 1 ≤ W) (hk : (k : ℝ) ≤ 33 * n)
    (h : ∀ i ∈ range k, n * M i ≤ 80 * H * (5 * W)) :
    ∑ i ∈ range k, M i ≤ 13200 * H * W := by
  have hn₀ : 0 < n := by linarith
  apply le_of_mul_le_mul_left _ hn₀
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ range k, 80 * H * (5 * W) := Finset.sum_le_sum h
    _ = (k : ℝ) * (80 * H * (5 * W)) := by simp
    _ ≤ 33 * n * (80 * H * (5 * W)) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

/-- Closure of the recursion. There is no uniform bound required on the number of levels. -/
theorem Calls.bound {d : ℕ} {W N : ℝ} (h : Calls d W N) : N ≤ factor d * W := by
  induction h with
  | @base d W w N hW hw cost =>
    have h₀ : H₀ ≤ factor d := by simpa [factor] using factor_mono (Nat.zero_le d)
    exact (cost.trans (corrections hW hw)).trans (mul_le_mul_of_nonneg_right h₀ (by linarith))
  | @direct d W n N hn hw cost =>
    have h₀ : (33 : ℝ) ≤ factor 0 := by norm_num [factor, H₀, H₂]
    exact (cost.trans (step_count hn).2).trans
      (mul_le_mul (h₀.trans (factor_mono (Nat.zero_le d))) hw (by linarith)
        (by linarith [factor_one d]))
  | @nested d W n N w J u M r hn hW hw hu hr sub cost ih =>
    rw [factor_succ]
    refine cost.trans (update_cost (factor_one d) hn hW (step_count hn).2 ?_)
    intro i hi
    have hC := factor_one d
    have hC₀ : 0 ≤ factor d := by linarith
    have hsum : ∑ j ∈ range (J i), M i j ≤ factor d * (6 * w i) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu i hi) hC₀)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦ (ih i hi j hj).trans
        (mul_le_mul_of_nonneg_right (factor_mono (hr i hi j hj))
          (le_trans zero_le_one (sub i hi j hj).one))
    have h1 := one_le_mul_of_one_le_of_one_le hC (hw i hi).1
    have hm : 13 * (∑ j ∈ range (J i), M i j) + 1 + 1 ≤ 80 * factor d * w i := by
      linarith only [hsum, h1]
    calc
      _ ≤ n * (80 * factor d * w i) := mul_le_mul_of_nonneg_left hm (by linarith)
      _ = 80 * factor d * (n * w i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw i hi).2 (by positivity)

theorem Calls.uniform {a b : Bool} {W N : ℝ} (h : Calls (rank s t a b) W N) :
    N ≤ factor 4 * W :=
  h.bound.trans (mul_le_mul_of_nonneg_right (factor_mono (rank_le_four _ _ _ _))
    (zero_le_one.trans h.one))

/-! ## Original units and restarts -/

/-- The coupling bound in unscaled coordinates, with the additive unit. -/
def originalTarget (μx μy D E F : ℝ) : ℝ :=
  1 + √(max (D / μx) (E / μy)) + F / √(μx * μy) + √(F * √(D * E) / (μx * μy))

theorem unnormalize {μx μy D E : ℝ} (F : ℝ) (hx : 0 < μx) (hy : 0 < μy)
    (hD : 0 ≤ D) (hE : 0 ≤ E) :
    target (D / μx) (E / μy) (F / √(μx * μy)) = originalTarget μx μy D E F := by
  unfold target originalTarget
  rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg hD hE), div_mul_div_comm,
    Real.mul_self_sqrt (mul_nonneg hx.le hy.le)]

/-- Simultaneous one-run estimates for any three call trees at the optimized parameters. -/
theorem separation {μx μy D E F Lf Lg Nf Ng NG : ℝ} {a b : Bool}
    (hx : 0 < μx) (hy : 0 < μy) (hD : 0 ≤ D) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hs : s = chosenS (D / μx) (E / μy) (F / √(μx * μy)))
    (ht : t = chosenT (D / μx) (E / μy) (F / √(μx * μy)))
    (hf : Calls (rank s t a b) (weight (Lf / μx - 1)) Nf)
    (hg : Calls (rank s t a b) (weight (Lg / μy - 1)) Ng)
    (hG : Calls (rank s t a b) (coupling s t (D / μx) (E / μy)) NG) :
    Nf ≤ factor 4 * √(Lf / μx) ∧ Ng ≤ factor 4 * √(Lg / μy) ∧
    NG ≤ 3 * factor 4 * originalTarget μx μy D E F := by
  have hw (x : ℝ) : weight (x - 1) = √x := by unfold weight; rw [show 1 + (x - 1) = x by ring]
  refine ⟨by simpa only [hw] using hf.uniform, by simpa only [hw] using hg.uniform, ?_⟩
  have h := (optimize (div_nonneg hD hx.le) (div_nonneg hE hy.le)
    (div_nonneg hF (sqrt_nonneg (μx * μy)))).2.2.2
  rw [← hs, ← ht, unnormalize F hx hy hD hE] at h
  exact hG.uniform.trans ((mul_le_mul_of_nonneg_left h
    (zero_le_one.trans (factor_one 4))).trans_eq (by ring))

def restarts (ε : ℝ) : ℕ := ⌈Real.logb 2 (1 / ε)⌉₊

theorem restart_accuracy {ε : ℝ} (hε : 0 < ε) (R : ℕ → ℝ) (hR : 0 ≤ R 0)
    (half : ∀ i, R (i + 1) ≤ R i / 2) : R (restarts ε) ≤ ε * R 0 := by
  have hp (k : ℕ) : R k ≤ 1 / 2 ^ k * R 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← div_div]
      linarith [half k]
  have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (show 0 < 1 / ε by positivity)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at hlog
  exact (hp _).trans (mul_le_mul_of_nonneg_right
    ((one_div_le (by positivity) hε).mpr hlog) hR)

theorem restart_calls {U ε : ℝ} {N : ℕ → ℝ} (h : ∀ i ∈ range (restarts ε), N i ≤ U) :
    ∑ i ∈ range (restarts ε), N i ≤ (restarts ε : ℝ) * U := by
  simpa using Finset.sum_le_sum h

end Saddle.Budgets
