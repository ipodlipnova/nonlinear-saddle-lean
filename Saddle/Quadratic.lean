import Saddle.Chain
import Saddle.Resisting
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Scalar certificates for the two quadratic lower chains

Each right boundary has a zero outgoing edge. This convention handles the
terminal stationarity equation in the same recurrence as the interior ones.
-/

noncomputable section
namespace Saddle.Quadratic
open Finset Real

def bilinear (c : ℝ) : ℝ := c / (1 + √(1 + c ^ 2))

def diagonal (D : ℝ) : ℝ := (√D - 1) / (√D + 1)

theorem bilinear_parameters {c : ℝ} (hc : 0 < c) :
    let q := bilinear c
    0 < q ∧ q < 1 ∧ 2 * q / (1 - q ^ 2) = c ∧
      -log q = arsinh (1 / c) ∧ -log q ≤ 1 / c := by
  intro q
  have hs : c < √(1 + c ^ 2) := (Real.lt_sqrt hc.le).mpr (by linarith)
  have hlo : 0 < q := by unfold q bilinear; positivity
  have hhi : q < 1 := by
    unfold q bilinear
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hlog : -log q = arsinh (1 / c) := by
    have hr : √(1 + (1 / c) ^ 2) = √(1 + c ^ 2) / c := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by positivity),
        div_pow, div_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    rw [← log_inv, arsinh, hr]
    unfold q bilinear
    rw [inv_div, add_div]
  refine ⟨hlo, hhi, ?_, hlog, ?_⟩
  · have hh : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hlo.le hhi (by decide))
    rw [div_eq_iff hh.ne']
    unfold q bilinear
    field_simp
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + c ^ 2 by positivity)]
  · rw [hlog]
    simpa only [sinh_arsinh] using
      self_le_sinh_iff.mpr (arsinh_nonneg_iff.mpr (show 0 ≤ 1 / c by positivity))

theorem diagonal_parameters {D : ℝ} (hD : 1 < D) :
    let q := diagonal D
    0 < q ∧ q < 1 ∧ 1 + 4 * q / (1 - q) ^ 2 = D ∧ -log q ≤ 2 / (√D - 1) := by
  intro q
  have hd : 0 < D := by linarith
  have hs : 1 < √D := (Real.lt_sqrt zero_le_one).mpr (by simpa)
  have hp : 0 < q := by unfold q diagonal; exact div_pos (by linarith) (by positivity)
  have hu : q < 1 := by
    unfold q diagonal
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨hp, hu, ?_, ?_⟩
  · rw [← eq_sub_iff_add_eq', div_eq_iff (pow_ne_zero 2 (sub_pos.mpr hu).ne')]
    unfold q diagonal
    field_simp
    nlinarith only [Real.sq_sqrt hd.le]
  · rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
    have h : 0 < √D - 1 := by linarith
    unfold q diagonal
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)

theorem diagonal_log {D : ℝ} (hD : 4 ≤ D) : -log (diagonal D) ≤ 4 / √D := by
  have hs : 2 ≤ √D := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  refine (diagonal_parameters (show 1 < D by linarith)).2.2.2.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

def J (q : ℝ) (m i : ℕ) : ℝ := q * (1 - q ^ (2 * (m - i))) / (1 - q ^ 2)

def u (q : ℝ) (m i : ℕ) : ℝ := q * (1 - q ^ (m - i)) / (1 - q) ^ 2

variable {q : ℝ} {m i : ℕ}

theorem edge_bounds (hq : 0 < q) (hu : q < 1) (m i : ℕ) :
    0 ≤ J q m i ∧ J q m i ≤ q / (1 - q ^ 2) ∧
    0 ≤ u q m i ∧ u q m i ≤ q / (1 - q) ^ 2 := by
  have hd : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.le hu (by decide))
  have aux (k : ℕ) : 0 ≤ q * (1 - q ^ k) ∧ q * (1 - q ^ k) ≤ q :=
    ⟨mul_nonneg hq.le (sub_nonneg.mpr (pow_le_one₀ hq.le hu.le)),
      by linarith only [mul_nonneg hq.le (pow_nonneg hq.le k)]⟩
  exact ⟨div_nonneg (aux _).1 hd.le, div_le_div_of_nonneg_right (aux _).2 hd.le,
    div_nonneg (aux _).1 (sq_nonneg _), div_le_div_of_nonneg_right (aux _).2 (sq_nonneg _)⟩

theorem terminal (q : ℝ) (m : ℕ) : J q m m = 0 ∧ u q m m = 0 := by simp [J, u]

theorem J_recurrence (hq : 0 < q) (hu : q < 1) (hi : i < m) :
    J q m i = q + q ^ 2 * J q m (i + 1) := by
  have hd : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.le hu (by decide))
  unfold J
  rw [show 2 * (m - i) = 2 * (m - (i + 1)) + 2 by omega, pow_add]
  field_simp
  ring

/-- At each positive index, including the last, both signed field components vanish. -/
theorem bilinear_stationarity (hq : 0 < q) (hu : q < 1) (hi : i < m) :
    q ^ (i + 1) - J q m i * q ^ i + J q m (i + 1) * q ^ (i + 2) = 0 := by
  rw [J_recurrence hq hu hi, pow_succ q i, pow_add]
  ring

theorem bilinear_origin (q : ℝ) (m : ℕ) :
    q ^ 0 + J q m 0 * q ^ 1 - (1 + q * J q m 0) = 0 := by ring

/-- The diagonal edge flux is the sum of all subsequent heights. -/
theorem diagonal_flux (hu : q < 1) (hi : i ≤ m) :
    u q m i * (q ^ i - q ^ (i + 1)) = ∑ j ∈ Ico (i + 1) (m + 1), q ^ j := by
  rw [geom_sum_Ico' hu.ne (Nat.succ_le_succ hi)]
  unfold u
  have hd := sub_pos.mpr hu
  have he : q ^ (m + 1) = q ^ i * q ^ (m - i) * q := by
    rw [← pow_add, ← pow_succ, show i + (m - i) = m by omega]
  rw [he, pow_succ q i]
  field_simp

theorem diagonal_stationarity (hu : q < 1) (hi : i < m) :
    q ^ (i + 1) - u q m i * (q ^ i - q ^ (i + 1)) +
      u q m (i + 1) * (q ^ (i + 1) - q ^ (i + 2)) = 0 := by
  rw [diagonal_flux hu hi.le, diagonal_flux hu (show i + 1 ≤ m from hi),
    sum_eq_sum_Ico_succ_bot (Nat.succ_lt_succ hi), sub_add_eq_sub_sub,
    sub_self, zero_sub, neg_add_cancel]

theorem diagonal_origin (hu : q < 1) (m : ℕ) :
    q ^ 0 + u q m 0 * (q ^ 0 - q ^ 1) - ∑ j ∈ range (m + 1), q ^ j = 0 := by
  rw [diagonal_flux hu (Nat.zero_le m), range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m), sub_self]

/-- Last index of the quadratic chain. -/
def chainLength (q ε : ℝ) : ℕ := ⌈4 * (-log ε) / (-log q)⌉₊

/-- Number of queries against which the tail is hidden. -/
def budget (q ε : ℝ) : ℕ := ⌊(-log ε) / (8 * -log q)⌋₊

variable {ε : ℝ}

theorem rounded_indices (hq : 0 < q) (hu : q < 1) (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    let m := chainLength q ε
    let T := budget q ε
    0 < m ∧ 32 * T ≤ m ∧ √ε ≤ q ^ (4 * T) ∧ q ^ (2 * (m + 1)) ≤ ε ^ 8 := by
  intro m T
  have hb : 0 < -log q := neg_pos.mpr (log_neg hq hu)
  have hε : 0 < -log ε := neg_pos.mpr (log_neg he (by linarith))
  have hm : 4 * (-log ε) ≤ (m : ℝ) * -log q :=
    (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have ht : (T : ℝ) * (8 * -log q) ≤ -log ε :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm' : 0 < (m : ℝ) := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg h hb.le]
    exact_mod_cast hm'
  · have ht' : 32 * (T : ℝ) ≤ m := by
      apply le_of_mul_le_mul_right _ hb
      linarith only [hm, ht]
    exact_mod_cast ht'
  · rw [← log_le_log_iff (by positivity) (by positivity), log_sqrt he.le, log_pow]
    push_cast
    linarith only [ht]
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    linarith only [hm, hb]

/-- Exact geometric energy of a subinterval of the saddle profile. -/
theorem geometric_energy (hq : 0 < q) (hu : q < 1) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (q ^ i) ^ 2 = (q ^ (2 * a) - q ^ (2 * b)) / (1 - q ^ 2) := by
  have hsq : q ^ 2 < 1 := pow_lt_one₀ hq.le hu (by decide)
  rw [pow_mul q 2 a, pow_mul q 2 b, ← geom_sum_Ico' hsq.ne hab]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Strict tail margin with the ceiling and floor of the paper. -/
theorem hidden_tail (hq : 0 < q) (hu : q < 1) (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    let m := chainLength q ε
    let T := budget q ε
    0 < m ∧ 2 * T ≤ m ∧
      2 * ε ^ 2 * (∑ i ∈ range (m + 1), (q ^ i) ^ 2) <
        ∑ i ∈ Ico (2 * T) (m + 1), (q ^ i) ^ 2 := by
  intro m T
  obtain ⟨hm, ht, htail, hend⟩ := rounded_indices hq hu he he'
  change 32 * T ≤ m at ht
  have hd : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.le hu (by decide))
  refine ⟨hm, by omega, ?_⟩
  rw [range_eq_Ico, geometric_energy hq hu (Nat.zero_le _),
    geometric_energy hq hu (show 2 * T ≤ m + 1 by omega), Nat.mul_zero, pow_zero,
    ← Nat.mul_assoc, show (2 * 2 : ℕ) = 4 by decide, ← mul_div_assoc]
  apply div_lt_div_of_pos_right _ hd
  have haux := Saddle.Chain.tail_margin he he'
  linarith only [haux, htail, hend, sq_nonneg ε, sqrt_nonneg ε,
    mul_nonneg (sq_nonneg ε) (pow_nonneg hq.le (2 * (m + 1)))]

theorem budget_lower (hq : 0 < q) (hu : q < 1) (he : 0 < ε) (he' : ε ≤ 1 / 2)
    {A : ℝ} (hA : A * (-log q) ≤ 1) :
    A * log (1 / ε) / 8 < (budget q ε : ℝ) + 1 := by
  have hb : 0 < -log q := neg_pos.mpr (log_neg hq hu)
  have hε : 0 < -log ε := neg_pos.mpr (log_neg he (by linarith))
  rw [one_div, log_inv, budget]
  refine lt_of_le_of_lt ?_ (Nat.lt_floor_add_one _)
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hA hε.le]

theorem bilinear_budget {c : ℝ} (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    c * log (1 / ε) / 8 < (budget (bilinear c) ε : ℝ) + 1 := by
  obtain ⟨hl, hu, _, _, hb⟩ := bilinear_parameters hc
  apply budget_lower hl hu he he'
  rw [mul_comm]
  exact (le_div_iff₀ hc).mp hb

theorem diagonal_budget {D : ℝ} (hD : 4 ≤ D) (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    √D * log (1 / ε) / 32 < (budget (diagonal D) ε : ℝ) + 1 := by
  obtain ⟨hl, hu, _, _⟩ := diagonal_parameters (show 1 < D by linarith)
  have hd : 0 < D := by linarith
  have hb : √D / 4 * -log (diagonal D) ≤ 1 := by
    linarith only [(le_div_iff₀ (Real.sqrt_pos.mpr hd)).mp (diagonal_log hD)]
  linarith only [budget_lower hl hu he he' hb]

open Saddle.Resisting

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- One common proof covers the bilinear saddle (second profile multiplier 1)
and the diagonal saddle (second profile multiplier 0). -/
theorem geometric_failure (hq : 0 < q) (hu : q < 1) (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    let T := budget q ε
    let d := chainLength q ε + 1
    ∀ (f : Point (Vec d) → ℝ) (H : Point (Vec d) → Point (Vec d))
      (ask out : History (Vec d) → Point (Vec d)),
      Saddle.Resisting.Chain H (coordPrefix d) T →
      ∀ (s : ℝ) (p : Point (Vec d)), (∀ i : Fin d, p.fst i = q ^ i.val) →
        (∀ i : Fin d, p.snd i = s * q ^ i.val) →
        ∃ R, ε * ‖rotate R p‖ < ‖out (history f H ask R T) - rotate R p‖ := by
  intro T d f H ask out hc s p hx hy
  obtain ⟨_, ht, htail⟩ := hidden_tail hq hu he he'
  refine relative_failure T (ht.trans (Nat.le_succ _)) f H ask out hc p
    (fun j ↦ q ^ j) (fun j ↦ s * q ^ j) hx hy ε he.le ?_
  have hsum (I : Finset ℕ) :
      ∑ i ∈ I, (s * q ^ i) ^ 2 = s ^ 2 * ∑ i ∈ I, (q ^ i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ _
  rw [hsum, hsum]
  have hp := mul_nonneg (sq_nonneg ε)
    (Finset.sum_nonneg (s := Finset.range d) (fun i _ ↦ sq_nonneg (q ^ i)))
  linarith only [htail, hp, mul_le_mul_of_nonneg_left htail.le (sq_nonneg s),
    mul_nonneg (sq_nonneg s) hp]

/-- Zero extension is harmless because the outgoing boundary coefficient vanishes. -/
def entry {d : ℕ} (x : Vec d) (i : ℕ) : ℝ := if h : i < d then x ⟨i, h⟩ else 0

def skewRow (q : ℝ) (m : ℕ) (x y : Vec (m + 1)) : ℕ → ℝ
  | 0 => entry x 0 + J q m 0 * entry y 1 - (1 + q * J q m 0)
  | i + 1 => entry x (i + 1) - J q m i * entry y i + J q m (i + 1) * entry y (i + 2)

def diffRow (q : ℝ) (m : ℕ) (x : Vec (m + 1)) : ℕ → ℝ
  | 0 => entry x 0 + u q m 0 * (entry x 0 - entry x 1) - ∑ j ∈ range (m + 1), q ^ j
  | i + 1 => entry x (i + 1) - u q m i * (entry x i - entry x (i + 1)) +
      u q m (i + 1) * (entry x (i + 1) - entry x (i + 2))

/-- The signed field for the skew tridiagonal chain. -/
def skewField (q : ℝ) (m : ℕ) (z : Point (Vec (m + 1))) : Point (Vec (m + 1)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ skewRow q m z.fst z.snd i.val),
    WithLp.toLp 2 (fun i ↦ skewRow q m z.snd z.fst i.val))

/-- The signed field of the weighted difference chain. -/
def diffField (q : ℝ) (m : ℕ) (z : Point (Vec (m + 1))) : Point (Vec (m + 1)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ diffRow q m z.fst i.val), z.snd)

private theorem entry_zero {d k : ℕ} {x : Vec d} (hx : x ∈ coordPrefix d k)
    (i : ℕ) (hi : k ≤ i) : entry x i = 0 := by
  unfold entry
  split
  · exact hx _ hi
  · rfl

theorem skew_support (q : ℝ) (m T : ℕ) :
    Saddle.Resisting.Chain (skewField q m) (coordPrefix (m + 1)) T := by
  intro t _ z hz
  have aux {x y : Vec (m + 1)} (hx : x ∈ coordPrefix (m + 1) (2 * t + 1))
      (hy : y ∈ coordPrefix (m + 1) (2 * t + 1)) (i : ℕ) (hi : 2 * (t + 1) ≤ i) :
      skewRow q m x y i = 0 := by
    cases i with
    | zero => omega
    | succ i =>
      rw [skewRow, entry_zero hx _ (by omega), entry_zero hy i (by omega),
        entry_zero hy (i + 2) (by omega)]
      ring
  exact ⟨fun i hi ↦ aux hz.1 hz.2 i.val hi, fun i hi ↦ aux hz.2 hz.1 i.val hi⟩

theorem diff_support (q : ℝ) (m T : ℕ) :
    Saddle.Resisting.Chain (diffField q m) (coordPrefix (m + 1)) T := by
  intro t _ z hz
  refine ⟨?_, fun i hi ↦ hz.2 i (by omega)⟩
  intro j hj
  change diffRow q m z.fst j.val = 0
  cases h : j.val with
  | zero => omega
  | succ i =>
    rw [diffRow, entry_zero hz.1 (i + 1) (by omega), entry_zero hz.1 i (by omega),
      entry_zero hz.1 (i + 2) (by omega)]
    ring

def profile (q s : ℝ) (m : ℕ) : Point (Vec (m + 1)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ q ^ i.val), WithLp.toLp 2 (fun i ↦ s * q ^ i.val))

private theorem rows_zero (hq : 0 < q) (hu : q < 1) (hm : 0 < m)
    (x : Vec (m + 1)) (hx : ∀ i : Fin (m + 1), x i = q ^ i.val)
    (j : Fin (m + 1)) : skewRow q m x x j.val = 0 ∧ diffRow q m x j.val = 0 := by
  have he (k : ℕ) (hk : k ≤ m) : entry x k = q ^ k := by
    rw [entry, dif_pos (by omega)]
    exact hx _
  cases hj : j.val with
  | zero =>
    rw [skewRow, diffRow, he 0 (by omega), he 1 hm]
    exact ⟨bilinear_origin q m, diagonal_origin hu m⟩
  | succ i =>
    have hi : i < m := by omega
    rw [skewRow, diffRow, he (i + 1) hi, he i hi.le]
    have hb := bilinear_stationarity hq hu hi
    have hd := diagonal_stationarity hu hi
    by_cases hi2 : i + 2 ≤ m
    · rw [he _ hi2]
      exact ⟨hb, hd⟩
    · have hJ : J q m (i + 1) = 0 := by
        rw [show i + 1 = m by omega, (terminal q m).1]
      have hU : u q m (i + 1) = 0 := by
        rw [show i + 1 = m by omega, (terminal q m).2]
      simp only [hJ, hU, zero_mul, add_zero] at hb hd ⊢
      exact ⟨hb, hd⟩

theorem stationary_profiles (hq : 0 < q) (hu : q < 1) (hm : 0 < m) :
    skewField q m (profile q 1 m) = 0 ∧ diffField q m (profile q 0 m) = 0 := by
  let x := (profile q 1 m).fst
  have hy : (profile q 1 m).snd = x := by
    apply PiLp.ext
    intro i
    change 1 * q ^ i.val = q ^ i.val
    rw [one_mul]
  have h := rows_zero hq hu hm x (fun _ ↦ rfl)
  constructor
  · unfold skewField
    rw [hy]
    apply WithLp.ofLp_injective 2
    exact Prod.ext (PiLp.ext fun i ↦ (h i).1) (PiLp.ext fun i ↦ (h i).1)
  · apply WithLp.ofLp_injective 2
    refine Prod.ext (PiLp.ext fun i ↦ (h i).2) (PiLp.ext fun i ↦ ?_)
    change 0 * q ^ i.val = 0
    rw [zero_mul]

/-- Concrete bilinear failure for the signed field and arbitrary value observations. -/
theorem bilinear_failure {c : ℝ} (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    let q := bilinear c
    let m := chainLength q ε
    let T := budget q ε
    let H := skewField q m
    let p := profile q 1 m
    c * log (1 / ε) / 8 < (T : ℝ) + 1 ∧ H p = 0 ∧
      ∀ (f : Point (Vec (m + 1)) → ℝ) (ask out : History (Vec (m + 1)) → Point (Vec (m + 1))),
      ∃ R, ε * ‖rotate R p‖ < ‖out (history f H ask R T) - rotate R p‖ := by
  intro q m T H p
  obtain ⟨hl, hu, _⟩ := bilinear_parameters hc
  have hm := (rounded_indices hl hu he he').1
  refine ⟨bilinear_budget hc he he', (stationary_profiles hl hu hm).1, ?_⟩
  intro f ask out
  exact geometric_failure hl hu he he' f H ask out (skew_support q m T) 1 p
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Concrete diagonal failure for the signed field and arbitrary value observations. -/
theorem diagonal_failure {D : ℝ} (hD : 4 ≤ D) (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    let q := diagonal D
    let m := chainLength q ε
    let T := budget q ε
    let H := diffField q m
    let p := profile q 0 m
    √D * log (1 / ε) / 32 < (T : ℝ) + 1 ∧ H p = 0 ∧
      ∀ (f : Point (Vec (m + 1)) → ℝ) (ask out : History (Vec (m + 1)) → Point (Vec (m + 1))),
      ∃ R, ε * ‖rotate R p‖ < ‖out (history f H ask R T) - rotate R p‖ := by
  intro q m T H p
  obtain ⟨hl, hu, _⟩ := diagonal_parameters (show 1 < D by linarith)
  have hm := (rounded_indices hl hu he he').1
  refine ⟨diagonal_budget hD he he', (stationary_profiles hl hu hm).2, ?_⟩
  intro f ask out
  exact geometric_failure hl hu he he' f H ask out (diff_support q m T) 0 p
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end Saddle.Quadratic

