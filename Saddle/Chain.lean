import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The nonlinear chain

The coordinate function below is restricted to the finite interval from zero to `r * N`
when computing squared norms. The pair of equal player vectors has twice each of those
energies. The error estimates use only the coordinates at shared nodes.
-/

noncomputable section
namespace Saddle.Chain

open Finset Real

/-- Ratio of consecutive squared heights. -/
def ratio (n : ℝ) : ℝ := n / (n + 2)

theorem ratio_bounds {n : ℝ} (hn : 16 ≤ n) : 8 / 9 ≤ ratio n ∧ ratio n < 1 := by
  have h : 0 < n + 2 := by linarith
  unfold ratio
  constructor
  · rw [le_div_iff₀ h]
    linarith
  · rw [div_lt_iff₀ h]
    linarith

theorem ratio_log_bound {n : ℝ} (hn : 16 ≤ n) : -log (ratio n) ≤ 2 / n := by
  have hp : 0 < n := by linarith
  have h : 0 < ratio n := by unfold ratio; positivity
  calc
    -log (ratio n) = log (ratio n)⁻¹ := (log_inv _).symm
    _ ≤ (ratio n)⁻¹ - 1 := log_le_sub_one_of_pos (inv_pos.mpr h)
    _ = 2 / n := by rw [ratio, inv_div]; field_simp; ring

/-- Coordinates of one of the two players at the proposed saddle. -/
def height (ρ : ℝ) (r i : ℕ) : ℝ :=
  if i % r = 0 then (√ρ) ^ (i / r) else (√ρ) ^ (i / r) / (16 * √(r : ℝ))

theorem height_node {r : ℕ} (hr : 0 < r) (ρ : ℝ) (j : ℕ) :
    height ρ r (r * j) = (√ρ) ^ j := by
  simp [height, Nat.mul_div_cancel_left _ hr]

theorem height_node_sq {r : ℕ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    height ρ r (r * j) ^ 2 = ρ ^ j := by
  rw [height_node hr, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hρ]

theorem height_inside {r i : ℕ} (hi : 0 < i) (hir : i < r) (ρ : ℝ) (j : ℕ) :
    height ρ r (r * j + i) = (√ρ) ^ j / (16 * √(r : ℝ)) := by
  have hr : 0 < r := hi.trans hir
  rw [height, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hir,
    if_neg hi.ne', Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hir, zero_add]

theorem block_energy {r : ℕ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    ∑ i ∈ range r, height ρ r (r * j + i) ^ 2 =
      (1 + ((r : ℝ) - 1) / (256 * r)) * ρ ^ j := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [sum_range_succ', add_zero, height_node_sq hr hρ]
  have hinside : ∀ i ∈ range s,
      height ρ (s + 1) ((s + 1) * j + (i + 1)) ^ 2 =
        ρ ^ j / (256 * ((s : ℝ) + 1)) := by
    intro i hi
    rw [height_inside (Nat.succ_pos _) (Nat.succ_lt_succ (mem_range.mp hi)),
      div_pow, mul_pow, ← pow_mul, Nat.mul_comm j, pow_mul, Real.sq_sqrt hρ,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  rw [sum_congr rfl hinside, sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

theorem total_energy {r : ℕ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) :
    ∑ i ∈ range (r * N + 1), height ρ r i ^ 2 =
      (∑ j ∈ range (N + 1), ρ ^ j) +
        ((r : ℝ) - 1) / (256 * r) * ∑ j ∈ range N, ρ ^ j := by
  have hblocks : ∑ i ∈ range (r * N), height ρ r i ^ 2 =
      (1 + ((r : ℝ) - 1) / (256 * r)) * ∑ j ∈ range N, ρ ^ j := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, sum_range_add, ih, block_energy hr hρ, sum_range_succ, mul_add]
  rw [sum_range_succ, hblocks, height_node_sq hr hρ, sum_range_succ]
  ring

theorem energy_upper {r : ℕ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ < 1) (N : ℕ) :
    ∑ i ∈ range (r * N + 1), height ρ r i ^ 2 ≤ (257 / 256) / (1 - ρ) := by
  have hd : 0 < 1 - ρ := by linarith
  have hsum (k : ℕ) : ∑ j ∈ range k, ρ ^ j ≤ 1 / (1 - ρ) := by
    rw [geom_sum_eq h1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hρ _)) hd.le
  have hc : ((r : ℝ) - 1) / (256 * r) ≤ 1 / 256 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [total_energy hr hρ]
  refine (add_le_add (hsum _) (mul_le_mul hc (hsum N) ?_ (by norm_num))).trans ?_
  · exact sum_nonneg fun _ _ ↦ pow_nonneg hρ _
  · ring_nf
    exact le_rfl

/-- The tail of the actual coordinate vector contains every node at or beyond block k. -/
theorem node_energy_le_tail {r k N q : ℕ} (hr : 0 < r) (hq : q ≤ r * k)
    (hk : k ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ < 1) :
    (ρ ^ k - ρ ^ (N + 1)) / (1 - ρ) ≤
      ∑ i ∈ Ico q (r * N + 1), height ρ r i ^ 2 := by
  have hinj : Set.InjOn (fun j : ℕ ↦ r * j) (Ico k (N + 1) : Finset ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hr hab
  have hsub : (Ico k (N + 1)).image (fun j ↦ r * j) ⊆ Ico q (r * N + 1) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨ha, hb⟩ := mem_Ico.mp hj
    exact mem_Ico.mpr ⟨hq.trans (Nat.mul_le_mul_left r ha),
      Nat.lt_succ_of_le (Nat.mul_le_mul_left r (Nat.le_of_lt_succ hb))⟩
  rw [← geom_sum_Ico' h1.ne (Nat.le_succ_of_le hk)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i ↦ height ρ r i ^ 2) (fun _ _ _ ↦ sq_nonneg _))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl fun j _ ↦ (height_node_sq hr hρ j).symm)

theorem tail_margin {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 2) :
    2 * δ ^ 2 * (257 / 256) < 8 / 9 * √δ - δ ^ 8 := by
  have hs : 4 / 3 * δ ≤ √δ := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hp : δ ^ 7 ≤ (1 / 2 : ℝ) ^ 7 := by gcongr
  have hp' := mul_le_mul_of_nonneg_right hp hd.le
  nlinarith [mul_le_mul_of_nonneg_right hd' hd.le]

/-- The paper writes the denominators using `-log √ρ`, half of `-log ρ`. -/
def blocks (n δ : ℝ) : ℕ := ⌈8 * (-log δ) / (-log (ratio n))⌉₊

def budget (n δ : ℝ) (r : ℕ) : ℕ := ⌊(r : ℝ) * (-log δ) / (4 * -log (ratio n))⌋₊

theorem budget_lower {n δ : ℝ} (hn : 16 ≤ n) (hd : 0 < δ) (hd' : δ ≤ 1 / 2) (r : ℕ) :
    n * r * log (1 / δ) / 8 < (budget n δ r : ℝ) + 1 := by
  have hpos : 0 < n := by linarith
  obtain ⟨hl, hu⟩ := ratio_bounds hn
  have hb : 0 < -log (ratio n) := neg_pos.mpr (log_neg (by linarith) hu)
  have he : 0 < -log δ := neg_pos.mpr (log_neg hd (by linarith))
  rw [one_div, log_inv, budget]
  refine lt_of_le_of_lt ?_ (Nat.lt_floor_add_one _)
  rw [le_div_iff₀ (by positivity)]
  have hb' := (le_div_iff₀ hpos).mp (ratio_log_bound hn)
  nlinarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ (r : ℝ) * -log δ by positivity)]

theorem rounded_tail_indices {n δ : ℝ} (hn : 16 ≤ n) (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    {r : ℕ} (hr : 0 < r) :
    let N := blocks n δ
    let T := budget n δ r
    let k := ⌈2 * (T : ℝ) / r⌉₊
    0 < N ∧ 2 * T ≤ r * N ∧ 2 * T ≤ r * k ∧ k ≤ N ∧
      8 / 9 * √δ ≤ ratio n ^ k ∧ ratio n ^ (N + 1) ≤ δ ^ 8 := by
  intro N T k
  obtain ⟨hl, hu⟩ := ratio_bounds hn
  have hρ : 0 < ratio n := by linarith
  have hb : 0 < -log (ratio n) := neg_pos.mpr (log_neg hρ hu)
  have he : 0 < -log δ := neg_pos.mpr (log_neg hd (by linarith))
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hN : 8 * (-log δ) ≤ (N : ℝ) * -log (ratio n) :=
    (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hT : (T : ℝ) * (4 * -log (ratio n)) ≤ (r : ℝ) * -log δ :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hTN : 2 * (T : ℝ) ≤ (r : ℝ) * N := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith only [hT, mul_le_mul_of_nonneg_left hN hr'.le,
      show 0 ≤ (r : ℝ) * -log δ by positivity]
  have hk : 2 * (T : ℝ) ≤ (k : ℝ) * r := (div_le_iff₀ hr').mp (Nat.le_ceil _)
  have hk' : (k : ℝ) < 2 * (T : ℝ) / r + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, by exact_mod_cast hTN, ?_, ?_, ?_, ?_⟩
  · have hNp : 0 < (N : ℝ) := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg h hb.le]
    exact_mod_cast hNp
  · rw [Nat.mul_comm r]
    exact_mod_cast hk
  · exact Nat.ceil_le.mpr ((div_le_iff₀ hr').mpr (by rwa [mul_comm (N : ℝ)]))
  · refine (mul_le_mul_of_nonneg_right hl (Real.sqrt_nonneg _)).trans ?_
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul hρ.ne' (by positivity),
      log_sqrt hd.le, log_pow]
    have hkr := (lt_div_iff₀ hr').mp (show (k : ℝ) - 1 < 2 * (T : ℝ) / r by linarith)
    apply le_of_mul_le_mul_right _ hr'
    nlinarith only [hT, mul_le_mul_of_nonneg_right hkr.le hb.le]
  · rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    linarith

/-- Quantitative lower estimate for the actual hidden coordinates at the rounded budget. -/
theorem hidden_tail {n δ : ℝ} (hn : 16 ≤ n) (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    {r : ℕ} (hr : 0 < r) :
    let N := blocks n δ
    let T := budget n δ r
    let w := height (ratio n) r
    0 < N ∧ 2 * T ≤ r * N ∧ n * r * log (1 / δ) / 8 < (T : ℝ) + 1 ∧
      2 * δ ^ 2 * (∑ i ∈ range (r * N + 1), w i ^ 2) <
        ∑ i ∈ Ico (2 * T) (r * N + 1), w i ^ 2 := by
  intro N T w
  obtain ⟨hl, hu⟩ := ratio_bounds hn
  have hρ : 0 ≤ ratio n := by linarith
  obtain ⟨hN, hT, hTk, hk, hk', hN'⟩ := rounded_tail_indices hn hd hd' hr
  refine ⟨hN, hT, budget_lower hn hd hd' _, ?_⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (energy_upper hr hρ hu N)
    (show 0 ≤ 2 * δ ^ 2 by positivity)) ?_
  refine lt_of_lt_of_le ?_ (node_energy_le_tail hr hTk hk hρ hu)
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right ((tail_margin hd hd').trans_le (sub_le_sub hk' hN'))
    (sub_pos.mpr hu)

/-- Both missing boundary edges are assigned zero weight. -/
def edge (n : ℝ) (N i : ℕ) : ℝ :=
  if i = 0 then 0 else n * (1 - ratio n ^ (N + 1 - i))

theorem edge_terminal (n : ℝ) (N : ℕ) : edge n N (N + 1) = 0 := by
  simp [edge]

theorem edge_bounds {n : ℝ} (hn : 16 ≤ n) (N i : ℕ) :
    0 ≤ edge n N i ∧ edge n N i ≤ n := by
  obtain ⟨hl, hu⟩ := ratio_bounds hn
  have hρ : 0 ≤ ratio n := by linarith
  have hp : 0 ≤ n := by linarith
  unfold edge
  split
  · exact ⟨le_rfl, hp⟩
  · exact ⟨mul_nonneg hp (sub_nonneg.mpr (pow_le_one₀ hρ hu.le)),
      mul_le_of_le_one_right hp (sub_le_self _ (pow_nonneg hρ _))⟩

theorem edge_recurrence {n : ℝ} (hn : 16 ≤ n) {i N : ℕ} (hi : 0 < i) (hiN : i ≤ N) :
    edge n N i / ratio n = 2 + edge n N (i + 1) := by
  have hp : 0 < n := by linarith
  have hρ : 0 < ratio n := by unfold ratio; positivity
  have hnρ : (n + 2) * ratio n = n := mul_div_cancel₀ _ (by linarith)
  rw [edge, if_neg hi.ne', edge, if_neg (Nat.succ_ne_zero _),
    show N + 1 - i = N - i + 1 by omega, Nat.add_sub_add_right, pow_succ,
    div_eq_iff hρ.ne']
  nlinarith only [hnρ]

/-- Here `u` and `v` are the two end derivatives of U at the flat block. -/
def correction (n scale u v : ℝ) (N i : ℕ) : ℝ :=
  scale * (edge n N (i + 1) * u + edge n N i / ratio n * v)

theorem correction_bounds {n scale u v : ℝ} (hn : 16 ≤ n)
    (hs : 0 ≤ scale) (hs' : scale ≤ 1 / (100000 * n))
    (hu : 0 ≤ u) (hu' : u ≤ 7) (hv : 0 ≤ v) (hv' : v ≤ 5) (N i : ℕ) :
    0 ≤ correction n scale u v N i ∧ correction n scale u v N i < 1 / 5000 := by
  obtain ⟨hl, _⟩ := ratio_bounds hn
  have hρ : 0 < ratio n := by linarith
  have hp : 0 < n := by linarith
  obtain ⟨ha, ha'⟩ := edge_bounds hn N (i + 1)
  obtain ⟨hb, hb'⟩ := edge_bounds hn N i
  have hbn : edge n N i / ratio n ≤ 9 * n / 8 := by
    rw [div_le_iff₀ hρ]
    nlinarith
  unfold correction
  constructor
  · positivity
  · calc
      _ ≤ 1 / (100000 * n) * (n * 7 + 9 * n / 8 * 5) :=
        mul_le_mul hs' (add_le_add (mul_le_mul ha' hu' hu hp.le)
          (mul_le_mul hbn hv' hv (by positivity))) (by positivity) (by positivity)
      _ < 1 / 5000 := by field_simp; linarith

/-- Node stationarity after inserting the endpoint gradient formula from the two
adjacent blocks. This identity applies independently to both player scalings. -/
theorem node_equation {n : ℝ} (hn : 16 ≤ n) {i N : ℕ} (hi : i ≤ N)
    (scale u v : ℝ) :
    let h := (√(ratio n)) ^ i
    (2 - correction n scale u v N i) * h +
      edge n N (i + 1) * h - edge n N i * h / ratio n +
      scale * (edge n N (i + 1) * h * u + edge n N i * h / ratio n * v) -
      (if i = 0 then 2 + edge n N 1 else 0) = 0 := by
  intro h
  by_cases h0 : i = 0
  · subst i
    simp [h, correction, edge]
    ring
  · rw [if_neg h0, correction, mul_div_right_comm (edge n N i) h,
      edge_recurrence hn (Nat.pos_of_ne_zero h0) hi]
    ring

/-- Bounds for the curvature loss and for the diagonal block Lipschitz coefficients. -/
theorem curvature_arithmetic {C M E B : ℝ} (hM : M = 100 * C) (hB : |B| ≤ 51 * C * E) :
    0 ≤ M * E + B ∧ M * E + B ≤ 2 * M * E := by
  rw [abs_le] at hB
  subst M
  constructor <;> nlinarith

theorem diagonal_arithmetic {M t r : ℝ} (hM : 1 ≤ M) (ht : 1 ≤ t) (hr : 2 ≤ r) :
    2 + 17 / 8 * (1024 + 14352 * M * t) * r ^ 2 ≤ 40000 * M * t * r ^ 2 := by
  have hmt : 1 ≤ M * t := one_le_mul_of_one_le_of_one_le hM ht
  have hr' : 4 ≤ r ^ 2 := by nlinarith
  nlinarith only [hr', mul_le_mul_of_nonneg_right hmt (sq_nonneg r)]

/-- With a ≥ b, either a quadratic construction or a nonlinear chain with integer
parameters covers the squared mixed term. The constants C₀ and C₁
may include the factor of three for the localized version. -/
theorem tune {a b c C₀ C₁ : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 ≤ c)
    (h₀ : 0 < C₀) (h₁ : 0 < C₁) :
    c * √(a * b) ≤ 16 * C₁ * a ∨ c * √(a * b) ≤ 4 * C₀ / C₁ * c ^ 2 ∨
    ∃ (n r : ℕ) (θ : ℝ), 16 ≤ n ∧ 2 ≤ r ∧ 1 ≤ θ ∧ θ ≤ n ∧
      C₀ * n * θ * (r : ℝ) ^ 2 ≤ a ∧ C₀ * n * (r : ℝ) ^ 2 / θ ≤ b ∧ C₁ * n ≤ c ∧
      c * √(a * b) ≤ 8 * C₀ * C₁ * ((n : ℝ) * r) ^ 2 := by
  let m := √(a * b)
  have ha := hb.trans_le hab
  have hm : 0 < m := by unfold m; positivity
  have hm2 : m ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hma : m ≤ a := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ha.le
    rw [hm2, sq]
    exact mul_le_mul_of_nonneg_left hab ha.le
  by_cases hsmall : c < 16 * C₁
  · exact Or.inl (mul_le_mul hsmall.le hma hm.le (by positivity))
  let n := ⌊c / C₁⌋₊
  have hn : 16 ≤ n := Nat.le_floor ((le_div_iff₀ h₁).mpr (by push_cast; linarith))
  have hn16 : 16 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hcn : C₁ * n ≤ c := by
    rw [mul_comm]
    exact (le_div_iff₀ h₁).mp (Nat.floor_le (by positivity))
  have hnc : c ≤ 2 * C₁ * n := by
    have h : c / C₁ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith only [(div_lt_iff₀ h₁).mp h, mul_le_mul_of_nonneg_left hn16 h₁.le, h₁]
  let θ := a / m
  have ht : 1 ≤ θ := (le_div_iff₀ hm).mpr (by simpa using hma)
  have ht0 : 0 < θ := by linarith
  have hta : θ * m = a := div_mul_cancel₀ _ hm.ne'
  have htb : m = b * θ := by
    unfold θ
    rw [← mul_div_assoc, eq_div_iff hm.ne', ← sq, hm2, mul_comm]
  by_cases hlarge : (n : ℝ) < θ
  · left
    calc
      _ ≤ 2 * C₁ * n * m := mul_le_mul_of_nonneg_right hnc hm.le
      _ ≤ 2 * C₁ * θ * m := by gcongr
      _ ≤ 16 * C₁ * a := by rw [mul_assoc, hta]; nlinarith
  right
  let R := √(m / (C₀ * n))
  have hR : 0 < R := by unfold R; positivity
  have hR2 : R ^ 2 * (C₀ * n) = m := by
    rw [show R ^ 2 = m / (C₀ * n) from Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  by_cases hshort : R < 2
  · left
    have hm' : m ≤ 4 * (C₀ * n) := by
      nth_rw 1 [← hR2]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hR, hshort]) (by positivity)
    have hmc : m ≤ 4 * C₀ / C₁ * c := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h₁]
      nlinarith only [mul_le_mul_of_nonneg_right hm' h₁.le,
        mul_le_mul_of_nonneg_left hcn h₀.le]
    calc
      _ ≤ c * (4 * C₀ / C₁ * c) := mul_le_mul_of_nonneg_left hmc hc
      _ = _ := by ring
  right
  let r := ⌊R⌋₊
  have hr : 2 ≤ r := Nat.le_floor (by push_cast; linarith)
  have hr2 : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrR : (r : ℝ) ≤ R := Nat.floor_le hR.le
  have hRr : R ≤ 2 * r := by linarith [show R < (r : ℝ) + 1 from Nat.lt_floor_add_one R]
  have hfit : C₀ * n * (r : ℝ) ^ 2 ≤ m := by
    rw [mul_comm, ← hR2]
    gcongr
  refine ⟨n, r, θ, hn, hr, ht, le_of_not_gt hlarge, ?_, ?_, hcn, ?_⟩
  · nlinarith only [hta, mul_le_mul_of_nonneg_left hfit ht0.le]
  · exact (div_le_iff₀ ht0).mpr (hfit.trans_eq htb)
  · have hm' : m ≤ (2 * r : ℝ) ^ 2 * (C₀ * n) := by
      rw [← hR2]
      gcongr
    calc
      _ ≤ 2 * C₁ * n * ((2 * r : ℝ) ^ 2 * (C₀ * n)) :=
        mul_le_mul hnc hm' hm.le (by positivity)
      _ = _ := by ring

/-- Scaled coordinates xᵢ / wᵢ on a single block. -/
def scaled (r : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = r then x i else 16 * √(r : ℝ) * x i

/-- Zero-based indexing for the r rows of Lᵣ. -/
def diff (r : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  √(r : ℝ) * (scaled r x i - scaled r x (i + 1))

def diffEnergy (r : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range r, diff r x i ^ 2

/-- Extraction of the block starting at the node rj. -/
def extract (ρ : ℝ) (r : ℕ) (x : ℕ → ℝ) (j i : ℕ) : ℝ :=
  if i = r then x (r * (j + 1)) / √ρ else x (r * j + i)

theorem flat_block {r i : ℕ} (hr : 0 < r) (hi : i ≤ r) {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    scaled r (extract ρ r (height ρ r) j) i = (√ρ) ^ j := by
  by_cases hi0 : i = 0
  · subst i
    simp [scaled, extract, hr.ne, height_node hr]
  by_cases hir : i = r
  · subst i
    simp [scaled, extract, height_node hr, pow_succ, (Real.sqrt_pos.mpr hρ).ne']
  rw [scaled, if_neg (not_or.mpr ⟨hi0, hir⟩), extract, if_neg hir,
    height_inside (Nat.pos_of_ne_zero hi0) (lt_of_le_of_ne hi hir)]
  exact mul_div_cancel₀ _ (by positivity)

theorem flat_diff {r : ℕ} (hr : 0 < r) {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ) :
    diffEnergy r (extract ρ r (height ρ r) j) = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [diff, flat_block hr (mem_range.mp hi).le hρ, flat_block hr (mem_range.mp hi) hρ,
    sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0)]

theorem scaled_displacement {r k : ℕ} (hr : 0 < r) (hk : k ≤ r) (x : ℕ → ℝ) :
    (x 0 - scaled r x k) ^ 2 ≤ diffEnergy r x := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have htel : ∑ i ∈ range k, diff r x i = √(r : ℝ) * (x 0 - scaled r x k) := by
    unfold diff
    rw [← mul_sum, sum_range_sub']
    simp [scaled]
  have hcs := sum_mul_sq_le_sq_mul_sq (range k) (fun _ ↦ (1 : ℝ)) (diff r x)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, htel,
    mul_pow, Real.sq_sqrt hp.le] at hcs
  apply le_of_mul_le_mul_left _ hp
  refine hcs.trans (mul_le_mul (by exact_mod_cast hk) ?_
    (sum_nonneg fun _ _ ↦ sq_nonneg _) hp.le)
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ ↦ sq_nonneg _)

theorem endpoint_displacement {r : ℕ} (hr : 0 < r) (x : ℕ → ℝ) :
    (x 0 - x r) ^ 2 ≤ diffEnergy r x := by
  simpa [scaled] using scaled_displacement hr le_rfl x

/-- Block coercivity. The right endpoint is counted separately as the next node. -/
theorem inside_bound {r : ℕ} (hr : 0 < r) (x : ℕ → ℝ) :
    128 * (∑ i ∈ range r, x i ^ 2) ≤ 129 * x 0 ^ 2 + diffEnergy r x := by
  have hpoint (i : ℕ) (hi : 0 < i) (hi' : i < r) :
      128 * (r : ℝ) * x i ^ 2 ≤ x 0 ^ 2 + diffEnergy r x := by
    have h := scaled_displacement hr hi'.le x
    rw [scaled, if_neg (not_or.mpr ⟨hi.ne', hi'.ne⟩)] at h
    have hs := sq_nonneg (2 * x 0 - 16 * √(r : ℝ) * x i)
    nlinarith only [h, hs, congrArg (fun t ↦ t * x i ^ 2) (Real.sq_sqrt (Nat.cast_nonneg r))]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [sum_range_succ']
  have hs := sum_le_sum (s := range s) (fun i hi ↦
    hpoint (i + 1) (Nat.succ_pos _) (Nat.succ_lt_succ (mem_range.mp hi)))
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at hs
  have he : 0 ≤ diffEnergy (s + 1) x := sum_nonneg fun _ _ ↦ sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < ((s + 1 : ℕ) : ℝ) by positivity)
  push_cast at hs ⊢
  nlinarith only [hs, he, sq_nonneg (x 0)]

theorem global_coercivity {r : ℕ} (hr : 0 < r) (N : ℕ) (ρ : ℝ) (x : ℕ → ℝ) :
    128 * (∑ i ∈ range (r * N + 1), x i ^ 2) ≤
      129 * (∑ j ∈ range (N + 1), x (r * j) ^ 2) +
        ∑ j ∈ range N, diffEnergy r (extract ρ r x j) := by
  have hblocks : 128 * (∑ i ∈ range (r * N), x i ^ 2) ≤
      129 * (∑ j ∈ range N, x (r * j) ^ 2) + ∑ j ∈ range N, diffEnergy r (extract ρ r x j) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have he : ∑ i ∈ range r, extract ρ r x N i ^ 2 =
          ∑ i ∈ range r, x (r * N + i) ^ 2 := by
        exact sum_congr rfl fun i hi ↦ by rw [extract, if_neg (mem_range.mp hi).ne]
      have h := inside_bound hr (extract ρ r x N)
      rw [he, show extract ρ r x N 0 = x (r * N) by simp [extract, hr.ne]] at h
      rw [Nat.mul_succ, sum_range_add, sum_range_succ, sum_range_succ]
      linarith only [ih, h]
  rw [sum_range_succ, sum_range_succ]
  linarith only [hblocks, sq_nonneg (x (r * N))]

/-! ### The angular switch and the uncropped endpoint coupling -/

open Filter
open scoped Topology

theorem switch_sum (x : ℝ) : smoothTransition x + smoothTransition (1 - x) = 1 := by
  unfold smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - x)), ← add_div,
    div_self (smoothTransition.pos_denom x).ne']

/-- The factor s t makes the expression zero also at the origin. -/
def angular (s t : ℝ) : ℝ :=
  s * t * smoothTransition ((5 * s ^ 2 / (s ^ 2 + t ^ 2) - 1) / 3)

theorem angular_sum (s t : ℝ) : angular s t + angular t s = s * t := by
  by_cases hs : s = 0
  · simp [hs, angular]
  have hn : s ^ 2 + t ^ 2 ≠ 0 := by positivity
  have he : (5 * t ^ 2 / (t ^ 2 + s ^ 2) - 1) / 3 =
      1 - (5 * s ^ 2 / (s ^ 2 + t ^ 2) - 1) / 3 := by
    rw [add_comm (t ^ 2)]
    field_simp
    ring
  rw [angular, angular, he, mul_comm t s, ← mul_add, switch_sum, mul_one]

theorem angular_vanishes {s t : ℝ} (h : 4 * s ^ 2 < t ^ 2) : angular s t = 0 := by
  have hp : 0 < s ^ 2 + t ^ 2 := by nlinarith
  unfold angular
  rw [smoothTransition.zero_of_nonpos, mul_zero]
  have : 5 * s ^ 2 / (s ^ 2 + t ^ 2) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

def gate (u : ℝ) := 1 - smoothTransition ((256 * u ^ 2 - 1) / 3)

def patch (s t u : ℝ) :=
  if s = 0 then 0
  else (angular s t + 2 * u * deriv (fun l ↦ angular l t) s) * gate (u / s)

theorem patch_zero (s t : ℝ) : patch s t 0 = angular s t := by
  by_cases h : s = 0
  · simp [patch, angular, h]
  · have hg : gate 0 = 1 := by
      rw [gate, smoothTransition.zero_of_nonpos (by norm_num), sub_zero]
    simp [patch, h, hg]

theorem patch_off {s t u : ℝ} (h : s ^ 2 ≤ 64 * u ^ 2) : patch s t u = 0 := by
  by_cases hs : s = 0
  · simp [patch, hs]
  have hd : 1 ≤ (256 * (u / s) ^ 2 - 1) / 3 := by
    rw [div_pow]
    have : 1 / 64 ≤ u ^ 2 / s ^ 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  rw [patch, if_neg hs, gate, smoothTransition.one_of_one_le hd, sub_self, mul_zero]

/-- Bracket in the coupling before the two radial cutoffs. -/
def bracket (a b u v : ℝ) :=
  a * v - u * b + patch (a - u) (b - v) u - patch (b - v) (a - u) v

theorem bracket_bilinear {a b u v : ℝ} (ha : (a - u) ^ 2 ≤ 64 * u ^ 2)
    (hb : (b - v) ^ 2 ≤ 64 * v ^ 2) : bracket a b u v = a * v - u * b := by
  rw [bracket, patch_off ha, patch_off hb, add_zero, sub_zero]

theorem bracket_skew (a b u v : ℝ) : bracket a b u v = -bracket b a v u := by
  unfold bracket
  ring

/-- Cancellation along the right x coordinate. The proof uses the actual derivative of
the angular switch. In particular it includes the singular direction a = 0. -/
theorem bracket_dx {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    HasDerivAt (fun u ↦ bracket a b u 0) 0 0 := by
  by_cases ha : a = 0
  · subst a
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    have hc : ContinuousAt (fun u : ℝ ↦ 4 * (0 - u) ^ 2) 0 := by fun_prop
    filter_upwards [hc.eventually_lt (continuousAt_const (y := b ^ 2)) (by linarith)] with u hu
    have hv := angular_vanishes (s := 0 - u) (t := b) hu
    have hs := angular_sum (0 - u) b
    rw [bracket, sub_zero, patch_off (by nlinarith), patch_zero]
    linarith
  let f := fun s ↦ angular s b
  have hs : ContDiffAt ℝ 2 f a := by
    unfold f angular
    fun_prop (disch := exact hab.ne')
  have hf := (hs.differentiableAt (by decide)).hasDerivAt
  have hg := ((hs.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
  have hu := (hasDerivAt_id' (0 : ℝ)).const_sub a
  have h1 := hf.comp_of_eq 0 hu (by simp)
  have h2 := hg.comp_of_eq 0 hu (by simp)
  have h3 := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul h2
  have h4 : HasDerivAt (fun u ↦ 2 * f (a - u) + 2 * u * deriv f (a - u) - a * b) 0 0 := by
    convert ((h1.const_mul 2).add h3).sub_const (a * b) using 1 <;> first | rfl | simp
  apply h4.congr_of_eventuallyEq
  have hn : ContinuousAt (fun u : ℝ ↦ a - u) 0 := by fun_prop
  have hq : ContinuousAt (fun u : ℝ ↦ 256 * (u / (a - u)) ^ 2) 0 := by
    fun_prop (disch := simpa using ha)
  filter_upwards [hn.eventually_ne (show a - 0 ≠ 0 by simpa using ha),
    hq.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp)] with u hu' hq'
  have hg' : gate (u / (a - u)) = 1 := by
    rw [gate, smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  rw [bracket, sub_zero, patch_zero, patch, if_neg hu', hg']
  unfold f
  linarith [angular_sum (a - u) b]

theorem bracket_dy {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    HasDerivAt (fun v ↦ bracket a b 0 v) 0 0 := by
  simp_rw [bracket_skew a b]
  have h := (bracket_dx (a := b) (b := a) (by linarith)).neg
  rw [neg_zero] at h
  exact h

/-- Radial multipliers in K* and Φ. -/
def crop (s t u : ℝ) := smoothTransition (√(s ^ 2 + t ^ 2 + u ^ 2) - 1)

def outerGate (a b u v : ℝ) :=
  smoothTransition ((√(a ^ 2 + b ^ 2 + u ^ 2 + v ^ 2) - 2) / 2)

def cropped (a b u v : ℝ) :=
  a * v - u * b + crop (a - u) (b - v) u * patch (a - u) (b - v) u -
    crop (b - v) (a - u) v * patch (b - v) (a - u) v

/-- Full nonlinear coupling Φ on the pair of endpoints of a block. -/
def coupling (a b u v : ℝ) := outerGate a b u v * cropped a b u v

theorem coupling_skew (a b u v : ℝ) : coupling a b u v = -coupling b a v u := by
  have he : outerGate a b u v = outerGate b a v u := by
    unfold outerGate
    rw [show a ^ 2 + b ^ 2 + u ^ 2 + v ^ 2 = b ^ 2 + a ^ 2 + v ^ 2 + u ^ 2 by ring]
  unfold coupling cropped
  rw [he]
  ring

theorem coupling_bilinear {a b u v : ℝ} (hz : 16 ≤ a ^ 2 + b ^ 2 + u ^ 2 + v ^ 2)
    (ha : (a - u) ^ 2 ≤ 64 * u ^ 2) (hb : (b - v) ^ 2 ≤ 64 * v ^ 2) :
    coupling a b u v = a * v - u * b := by
  have h : 4 ≤ √(a ^ 2 + b ^ 2 + u ^ 2 + v ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  rw [coupling, cropped, patch_off ha, patch_off hb, outerGate,
    smoothTransition.one_of_one_le (by linarith)]
  ring

theorem outer_dx {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    HasDerivAt (fun u ↦ outerGate a b u 0) 0 0 := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).pow 2).const_add (a ^ 2 + b ^ 2)).add_const
    ((0 : ℝ) ^ 2)).sqrt (by simpa using hab.ne')
  have hg := (h.sub_const 2).div_const 2
  have hσ : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hcomp := (hσ _).hasDerivAt.comp 0 hg
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul,
    zero_div] at hcomp
  exact hcomp

theorem cropped_diff {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2) :
    DifferentiableAt ℝ (fun u ↦ cropped a b u 0) 0 := by
  have h2 : DifferentiableAt ℝ (fun u ↦ patch (b - 0) (a - u) 0) 0 := by
    simp_rw [sub_zero, patch_zero]
    unfold angular
    fun_prop (disch := simp; nlinarith)
  have h1 : DifferentiableAt ℝ (fun u ↦ patch (a - u) (b - 0) u) 0 := by
    have hc := (bracket_dx hab).differentiableAt
    have hl : DifferentiableAt ℝ (fun u ↦ a * 0 - u * b) 0 := by fun_prop
    have he : (fun u ↦ patch (a - u) (b - 0) u) =
        (fun u ↦ bracket a b u 0 + patch (b - 0) (a - u) 0 - (a * 0 - u * b)) := by
      funext u
      rw [bracket]
      ring
    rw [he]
    exact (hc.add h2).sub hl
  have hc1 : DifferentiableAt ℝ (fun u ↦ crop (a - u) (b - 0) u) 0 := by
    unfold crop
    fun_prop (disch := simpa using hab.ne')
  have hc2 : DifferentiableAt ℝ (fun u ↦ crop (b - 0) (a - u) 0) 0 := by
    unfold crop
    fun_prop (disch := simp; nlinarith)
  have hl : DifferentiableAt ℝ (fun u ↦ a * 0 - u * b) 0 := by fun_prop
  exact (hl.add (hc1.mul h1)).sub (hc2.mul h2)

theorem crop_one {s t u : ℝ} (h : 4 ≤ s ^ 2 + t ^ 2) : crop s t u = 1 := by
  have hs : 2 ≤ √(s ^ 2 + t ^ 2 + u ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact smoothTransition.one_of_one_le (by linarith)

/-- The full coupling has no right-endpoint gradient when the right endpoint is hidden. -/
theorem coupling_dx (a b : ℝ) : HasDerivAt (fun u ↦ coupling a b u 0) 0 0 := by
  rcases lt_trichotomy (a ^ 2 + b ^ 2) 4 with h | h | h
  · apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    have hc : ContinuousAt (fun u : ℝ ↦ a ^ 2 + b ^ 2 + u ^ 2 + 0 ^ 2) 0 := by fun_prop
    filter_upwards [hc.eventually_lt (continuousAt_const (y := (4 : ℝ))) (by simpa)] with u hu
    have hs : √(a ^ 2 + b ^ 2 + u ^ 2 + 0 ^ 2) ≤ 2 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    rw [coupling, outerGate, smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by norm_num)
  · have hp : 0 < a ^ 2 + b ^ 2 := by linarith
    have ho : outerGate a b 0 0 = 0 := by
      rw [outerGate, h, smoothTransition.zero_of_nonpos]
      norm_num
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))) (by norm_num)
    have hc := (outer_dx hp).mul (cropped_diff hp).hasDerivAt
    rw [ho, zero_mul, zero_mul, zero_add] at hc
    exact hc
  · have hp : 0 < a ^ 2 + b ^ 2 := by linarith
    have hc := (outer_dx hp).mul (bracket_dx hp)
    rw [zero_mul, mul_zero, zero_add] at hc
    apply hc.congr_of_eventuallyEq
    have hs : ContinuousAt (fun u : ℝ ↦ (a - u) ^ 2 + b ^ 2) 0 := by fun_prop
    filter_upwards [(continuousAt_const (y := (4 : ℝ))).eventually_lt hs (by simpa)] with u hu
    simp only [coupling, cropped, Pi.mul_apply, bracket, sub_zero, crop_one hu.le,
      crop_one (show 4 ≤ b ^ 2 + (a - u) ^ 2 by linarith), one_mul]

theorem coupling_dy (a b : ℝ) : HasDerivAt (fun v ↦ coupling a b 0 v) 0 0 := by
  simp_rw [coupling_skew a b]
  have h := (coupling_dx b a).neg
  rw [neg_zero] at h
  exact h

/-- The actual neighbourhood assertion used when differentiating at the saddle. -/
theorem coupling_near_diagonal {a b : ℝ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (a, b, a, b),
      coupling z.1 z.2.1 z.2.2.1 z.2.2.2 = z.1 * z.2.2.2 - z.2.2.1 * z.2.1 := by
  let z₀ := (a, b, a, b)
  have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ ↦
      z.1 ^ 2 + z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2) z₀ := by fun_prop
  have hx : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ ↦
      64 * z.2.2.1 ^ 2 - (z.1 - z.2.2.1) ^ 2) z₀ := by fun_prop
  have hy : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ ↦
      64 * z.2.2.2 ^ 2 - (z.2.1 - z.2.2.2) ^ 2) z₀ := by fun_prop
  have h₀ : ContinuousAt (fun _ ↦ (0 : ℝ)) z₀ := continuousAt_const
  have h₁ : ContinuousAt (fun _ ↦ (16 : ℝ)) z₀ := continuousAt_const
  filter_upwards [h₁.eventually_lt hc (by unfold z₀; nlinarith),
    h₀.eventually_lt hx (by unfold z₀; nlinarith),
    h₀.eventually_lt hy (by unfold z₀; nlinarith)] with z h h' h''
  exact coupling_bilinear h.le (sub_pos.mp h').le (sub_pos.mp h'').le

theorem coupling_near_origin :
    ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, 0, 0, 0),
      coupling z.1 z.2.1 z.2.2.1 z.2.2.2 = 0 := by
  have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ ↦
      z.1 ^ 2 + z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2) (0, 0, 0, 0) := by fun_prop
  filter_upwards [hc.eventually_lt (continuousAt_const (y := (4 : ℝ))) (by norm_num)] with z h
  rw [coupling, outerGate, smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((Real.sqrt_le_left (by norm_num)).mpr (by linarith))) (by norm_num)

/-- The angular support restricts the second variable, also after differentiating. -/
theorem patch_off_second {s t : ℝ} (h : 4 * s ^ 2 < t ^ 2) (u : ℝ) :
    patch s t u = 0 := by
  have hc : ContinuousAt (fun l : ℝ ↦ 4 * l ^ 2) s := by fun_prop
  have he : HasDerivAt (fun l ↦ angular l t) 0 s := by
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hc.eventually_lt (continuousAt_const (y := t ^ 2)) h] with l hl
    exact angular_vanishes hl
  simp [patch, he.deriv, angular_vanishes h]

theorem patch_smooth_off_origin (n : ℕ) {z : ℝ × ℝ × ℝ}
    (hz : 0 < z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ patch p.1 p.2.1 p.2.2) z := by
  by_cases hs : z.1 = 0
  · have hc : ContDiffAt ℝ n (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) z := contDiffAt_const
    apply hc.congr_of_eventuallyEq
    by_cases hu : z.2.2 = 0
    · have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ 4 * p.1 ^ 2) z := by fun_prop
      have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ 2) z := by fun_prop
      filter_upwards [h1.eventually_lt h2 (by simp [hs, hu] at hz ⊢; exact hz)] with p hp
      exact patch_off_second hp _
    · have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2) z := by fun_prop
      have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ 64 * p.2.2 ^ 2) z := by fun_prop
      filter_upwards [h1.eventually_lt h2 (by rw [hs]; norm_num; positivity)] with p hp
      exact patch_off hp.le
  let f := fun (p : ℝ × ℝ × ℝ) (s : ℝ) ↦ angular s p.2.1
  let g := fun p : ℝ × ℝ × ℝ ↦ p.1
  have hf : ContDiffAt ℝ (n + 1) (Function.uncurry f) (z, g z) := by
    unfold Function.uncurry f angular g
    fun_prop (disch := positivity)
  have hg : ContDiffAt ℝ n g z := by unfold g; fun_prop
  have hd : ContDiffAt ℝ n
      (fun p : ℝ × ℝ × ℝ ↦ deriv (fun l ↦ angular l p.2.1) p.1) z :=
    (hf.fderiv_succ hg).clm_apply contDiffAt_const
  have ha : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ angular p.1 p.2.1) z := by
    unfold angular
    fun_prop (disch := positivity)
  have hu : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ 2 * p.2.2) z := by fun_prop
  have hψ : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ gate (p.2.2 / p.1)) z := by
    unfold gate
    fun_prop (disch := exact hs)
  apply ((ha.add (hu.mul hd)).mul hψ).congr_of_eventuallyEq
  have hc : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.1) z := by fun_prop
  filter_upwards [hc.eventually_ne hs] with p hp
  rw [patch, if_neg hp]

def regularPatch (p : ℝ × ℝ × ℝ) : ℝ :=
  crop p.1 p.2.1 p.2.2 * patch p.1 p.2.1 p.2.2

theorem regularPatch_smooth (n : ℕ) : ContDiff ℝ n regularPatch := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : 0 < z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2
  · have hc : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ ↦ crop p.1 p.2.1 p.2.2) z := by
      unfold crop
      fun_prop (disch := exact hz.ne')
    exact hc.mul (patch_smooth_off_origin n hz)
  have hc : ContDiffAt ℝ n (fun _ : ℝ × ℝ × ℝ ↦ (0 : ℝ)) z := contDiffAt_const
  apply hc.congr_of_eventuallyEq
  have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) z := by
    fun_prop
  filter_upwards [h1.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by linarith)] with p hp
  rw [regularPatch, crop, smoothTransition.zero_of_nonpos, zero_mul]
  exact sub_nonpos.mpr (Real.sqrt_le_one.mpr hp.le)

theorem cropped_smooth (n : ℕ) (z : ℝ × ℝ × ℝ × ℝ) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ × ℝ ↦ cropped p.1 p.2.1 p.2.2.1 p.2.2.2) z := by
  have hl : ContDiffAt ℝ n
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1 * p.2.2.2 - p.2.2.1 * p.2.1) z := by fun_prop
  have h1 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ × ℝ ↦
      (p.1 - p.2.2.1, p.2.1 - p.2.2.2, p.2.2.1)) z := by fun_prop
  have h2 : ContDiffAt ℝ n (fun p : ℝ × ℝ × ℝ × ℝ ↦
      (p.2.1 - p.2.2.2, p.1 - p.2.2.1, p.2.2.2)) z := by fun_prop
  have hx := (regularPatch_smooth n).contDiffAt.comp z h1
  have hy := (regularPatch_smooth n).contDiffAt.comp z h2
  exact (hl.add hx).sub hy

/-- Smoothness of Φ to every finite order on the whole endpoint space. -/
theorem coupling_smooth (n : ℕ) :
    ContDiff ℝ n (fun z : ℝ × ℝ × ℝ × ℝ ↦ coupling z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : 0 < z.1 ^ 2 + z.2.1 ^ 2 + z.2.2.1 ^ 2 + z.2.2.2 ^ 2
  · have ho : ContDiffAt ℝ n
        (fun p : ℝ × ℝ × ℝ × ℝ ↦ outerGate p.1 p.2.1 p.2.2.1 p.2.2.2) z := by
      unfold outerGate
      fun_prop (disch := exact hz.ne')
    exact ho.mul (cropped_smooth n z)
  have hc : ContDiffAt ℝ n (fun _ : ℝ × ℝ × ℝ × ℝ ↦ (0 : ℝ)) z := contDiffAt_const
  apply hc.congr_of_eventuallyEq
  have ht : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2) z := by fun_prop
  filter_upwards [ht.eventually_lt (continuousAt_const (y := (4 : ℝ))) (by linarith)] with p hp
  rw [coupling, outerGate, smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((Real.sqrt_le_left (by norm_num)).mpr (by linarith))) (by norm_num)

end Saddle.Chain
