import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Conversion from a halving method to a relative residual, including the recursive solver. -/
noncomputable section
namespace Saddle.Residual

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Ids := Finset (Fin 3)
variable (C : Fin 3 → E → E) (L : Fin 3 → ℝ)

def op (m : ℝ) (β : E) (I : Ids) (z : E) : E :=
  m • z + β + ∑ a ∈ I, C a z

def cut (m : ℝ) (I : Ids) : Ids := I.filter fun a ↦ L a ≤ 2*m

def shift (m : ℝ) (β : E) (S : Ids) (b : E) : E :=
  β - m • b + ∑ a ∈ S, C a b

def Mono : Prop := ∀ a x y, 0 ≤ ⟪C a x - C a y, x - y⟫
def Lip : Prop := ∀ a x y, ‖C a x - C a y‖ ≤ L a * ‖x - y‖

omit [InnerProductSpace ℝ E] in
theorem tri (x y z : E) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm_sub] using dist_triangle x y z

theorem strong (h : Mono C) (m : ℝ) (β : E) (I : Ids) (x y : E) :
    m * ‖x-y‖ ^ 2 ≤ ⟪op C m β I x - op C m β I y, x-y⟫ := by
  have he : op C m β I x - op C m β I y =
      m • (x-y) + ∑ a ∈ I, (C a x - C a y) := by
    unfold op
    rw [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [he, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ h a x y)

theorem inverse_bound (h : Mono C) (m : ℝ) (β : E) (I : Ids) (x y : E) :
    m * ‖x-y‖ ≤ ‖op C m β I x - op C m β I y‖ := by
  rcases (norm_nonneg (x-y)).eq_or_lt with he | hp
  · rw [← he, mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc, ← sq]
  exact (strong C h m β I x y).trans
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))

theorem increment (m : ℝ) (β : E) (I S : Ids) (hs : S ⊆ I) (b z : E) :
    op C (2*m) (shift C m β S b) (I \ S) z - op C m β I z =
      m • (z-b) + ∑ a ∈ S, (C a b - C a z) := by
  unfold shift op
  rw [Finset.sum_sub_distrib, ← Finset.sum_sdiff hs (f := fun a ↦ C a z),
    smul_sub, two_mul, add_smul]
  abel

theorem change_bound (h : Lip C L) (m : ℝ) (hm : 0 < m) (β : E) (I : Ids)
    (b z : E) :
    ‖op C (2*m) (shift C m β (cut L m I) b) (I \ cut L m I) z - op C m β I z‖
      ≤ 7 * m * ‖z-b‖ := by
  let S := cut L m I
  have hs : S ⊆ I := Finset.filter_subset _ _
  rw [increment C m β I S hs b z]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_of_nonneg hm.le]
  have hc : (S.card : ℝ) ≤ 3 := by
    have hc' : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    exact_mod_cast hc'
  have hu : ‖∑ a ∈ S, (C a b - C a z)‖ ≤ 3 * (2*m*‖z-b‖) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _a ∈ S, 2*m*‖z-b‖ := by
        apply Finset.sum_le_sum
        intro a ha
        apply (h a b z).trans
        rw [norm_sub_rev b z]
        exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp ha).2 (norm_nonneg _)
      _ = S.card * (2*m*‖z-b‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  linarith only [hu]

abbrev Half (E : Type*) := ℝ → E → Ids → E → E
variable (half : Half E)

def Contracts : Prop := ∀ (m : ℝ), 0 < m → ∀ β I r, op C m β I r = 0 →
    ∀ u, ‖half m β I u - r‖ ≤ ‖u-r‖ / 2

def HasRoots : Prop := ∀ (m : ℝ), 0 < m → ∀ (β : E) (I : Ids), ∃ r, op C m β I r = 0

omit [InnerProductSpace ℝ E] in
theorem repeat_bound (f : E → E) (r u : E) (hc : ∀ x, ‖f x - r‖ ≤ ‖x-r‖ / 2)
    (n : ℕ) : 2^n * ‖f^[n] u - r‖ ≤ ‖u-r‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith [hc (f^[n] u)] :
      2 * ‖f (f^[n] u) - r‖ ≤ ‖f^[n] u - r‖) (by positivity)).trans ih

def solve : ℕ → ℝ → E → Ids → E → E
  | 0, m, β, _, _ => -(m⁻¹) • β
  | n+1, m, β, I, u =>
    if I = ∅ then -(m⁻¹) • β
    else
      let b := (half m β I)^[13] u
      let S := cut L m I
      solve n (2*m) (shift C m β S b) (I \ S) b

def Enough (n : ℕ) (m : ℝ) (I : Ids) : Prop :=
  ∀ a ∈ I, 0 < n ∧ L a ≤ 2^n * m

theorem enough_next (n : ℕ) (m : ℝ) (I : Ids) (hf : Enough L (n+1) m I) :
    Enough L n (2*m) (I \ cut L m I) := by
  intro a ha
  obtain ⟨hi, hs⟩ := Finset.mem_sdiff.mp ha
  have h := (hf a hi).2
  rw [pow_succ, mul_assoc] at h
  refine ⟨Nat.pos_of_ne_zero ?_, h⟩
  intro hn
  subst n
  exact hs (Finset.mem_filter.mpr ⟨hi, by simpa using h⟩)

def Certificate (m : ℝ) (β : E) (I : Ids) (u r v : E) : Prop :=
  ‖v-r‖ ≤ 6 / 8192 * ‖u-r‖ ∧ ‖op C m β I v‖ ≤ 35 / 1022 * m * ‖u-r‖

theorem empty (h : Mono C) (m : ℝ) (hm : 0 < m) (β u r : E)
    (hr : op C m β ∅ r = 0) : Certificate C m β ∅ u r (-(m⁻¹) • β) := by
  have hv : op C m β ∅ (-(m⁻¹) • β) = 0 := by
    simp [op, smul_smul, hm.ne']
  have hb := inverse_bound C h m β ∅ (-(m⁻¹) • β) r
  rw [hv, hr, sub_zero, norm_zero] at hb
  have hn := nonpos_of_mul_nonpos_right hb hm
  unfold Certificate
  rw [hv, norm_zero]
  exact ⟨hn.trans (by positivity), by positivity⟩

theorem step (h : Mono C) (hl : Lip C L) (m : ℝ) (hm : 0 < m) (β : E) (I : Ids)
    (u r b r' v : E) (hr : op C m β I r = 0)
    (hr' : op C (2*m) (shift C m β (cut L m I) b) (I \ cut L m I) r' = 0)
    (hb : 8192 * ‖b-r‖ ≤ ‖u-r‖)
    (ih : Certificate C (2*m) (shift C m β (cut L m I) b) (I \ cut L m I) b r' v) :
    Certificate C m β I u r v := by
  have hd := change_bound C L hl m hm β I b r
  rw [hr, sub_zero, norm_sub_rev r b] at hd
  have hi := inverse_bound C h (2*m) (shift C m β (cut L m I) b)
    (I \ cut L m I) r r'
  rw [hr', sub_zero] at hi
  have hrr : ‖r-r'‖ ≤ 7/2 * ‖b-r‖ := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hi, hd]
  have hbr : ‖b-r'‖ ≤ 9/2 * ‖b-r‖ := by linarith only [hrr, tri b r r']
  obtain ⟨hv, hu⟩ := ih
  have hvb : ‖v-b‖ ≤ 5 * ‖b-r‖ := by
    have hh := tri v r' b
    rw [norm_sub_rev r' b] at hh
    linarith only [hh, hv, hbr, norm_nonneg (b-r)]
  constructor
  · linarith only [hvb, hb, tri v b r]
  · have H := change_bound C L hl m hm β I b v
    have ht := tri (op C m β I v)
      (op C (2*m) (shift C m β (cut L m I) b) (I \ cut L m I) v) 0
    rw [sub_zero, sub_zero, norm_sub_rev (op C m β I v)] at ht
    linarith only [hu, H, ht, mul_le_mul_of_nonneg_left hbr hm.le,
      mul_le_mul_of_nonneg_left hb hm.le, mul_le_mul_of_nonneg_left hvb hm.le,
      mul_nonneg hm.le (norm_nonneg (b-r))]

theorem correctness (h : Mono C) (hl : Lip C L) (hex : HasRoots C)
    (hc : Contracts C half) (n : ℕ) (m : ℝ) (hm : 0 < m) (β : E) (I : Ids)
    (u r : E) (hr : op C m β I r = 0) (hf : Enough L n m I) :
    Certificate C m β I u r (solve C L half n m β I u) := by
  induction n generalizing m β I u r with
  | zero =>
    have he : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun a ha ↦ (Nat.lt_irrefl 0) (hf a ha).1
    subst I
    exact empty C h m hm β u r hr
  | succ n ih =>
    rw [solve]
    split
    · subst I
      exact empty C h m hm β u r hr
    · let b := (half m β I)^[13] u
      obtain ⟨r', hr'⟩ := hex (2*m) (by positivity)
        (shift C m β (cut L m I) b) (I \ cut L m I)
      have hb : 8192 * ‖b-r‖ ≤ ‖u-r‖ := by
        simpa only [show (2:ℝ)^13 = 8192 by norm_num] using
          repeat_bound (half m β I) r u (hc m hm β I r hr) 13
      exact step C L h hl m hm β I u r b r' _ hr hr' hb
        (ih _ (by positivity) _ _ _ _ hr' (enough_next L n m I hf))

theorem relative (h : Mono C) (hl : Lip C L) (hex : HasRoots C)
    (hc : Contracts C half) (n : ℕ) (β : E) (I : Ids) (u : E)
    (hf : Enough L n 1 I) :
    let v := solve C L half n 1 β I u
    ‖op C 1 β I v‖ ≤ 1/16 * ‖v-u‖ := by
  obtain ⟨r, hr⟩ := hex 1 one_pos β I
  obtain ⟨ha, he⟩ := correctness C L half h hl hex hc n 1 one_pos β I u r hr hf
  let v := solve C L half n 1 β I u
  have ht := tri u v r
  rw [norm_sub_rev u v] at ht
  change ‖op C 1 β I v‖ ≤ 1/16 * ‖v-u‖
  linarith only [ht, ha, he, norm_nonneg (u-r)]

end Saddle.Residual

