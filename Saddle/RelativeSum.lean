import Saddle.Terms
import Mathlib.Tactic.FinCases

/-! Regularization with actual component calls and arbitrary public affine parts. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Saddle.Weights Saddle.Residual Finset

variable {Ω U E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {O : System Ω U} {K D : Bill} {P Q : ℝ}

def mask {V : Type} [Zero V] (S : Ids) (i : Id) (v : V) : V := if i ∈ S then v else 0

theorem op_three (C : Id → E → E) (m : ℝ) (δ : E) (S : Ids) (x : E) :
    op C m δ S x = m • x + δ +
      (mask S 0 (C 0 x) + mask S 1 (C 1 x) + mask S 2 (C 2 x)) := by
  have he : ∑ i ∈ S, C i x = ∑ i, mask S i (C i x) := by
    simp [mask, sum_ite_mem]
  rw [op, he, Fin.sum_univ_three]

theorem scale_mask (S : Ids) (i : Id) (H W A : ℝ) (F : ℝ → ℝ) (h : W = F A)
    (K : Bill) (a : Id) :
    H * mask S i W * K a = H * F (mask S i A) * mask S i K a := by
  by_cases hi : i ∈ S <;> simp [mask, hi, h]

namespace Term

variable (p : Term O E P K) (q : Term O E Q D)

def select (S : Ids) (i : Id) (m : ℝ) (hm : 0 < m) (δ : E) :
    Term O E (mask S i (P/m)) (mask S i K) where
  fn w := if i ∈ S then (p.divide m hm δ).fn w else ((zero O E).divide m hm δ).fn w
  level w := by
    by_cases hi : i ∈ S <;> simp [hi, mask, divide]
  pos := by
    by_cases hi : i ∈ S <;> simp [mask, hi, div_nonneg p.pos hm.le]
  fee := by
    by_cases hi : i ∈ S <;> simp [mask, hi, p.fee]
  read x := by
    by_cases hi : i ∈ S
    · simp only [mask, if_pos hi]
      exact (p.divide m hm δ).read x
    · simp only [mask, if_neg hi]
      exact ((zero O E).divide m hm δ).read x

theorem select_grad (S : Ids) (i : Id) (m : ℝ) (hm : 0 < m) (δ : E) (w : Ω) (z : E) :
    ((p.select S i m hm δ).fn w).grad z = m⁻¹ • mask S i ((p.fn w).grad z) + δ := by
  by_cases hi : i ∈ S
  · simp [select, hi, mask, divide]
  · simp [select, hi, mask, divide, zero, zeroSmooth]

def pairOp (w : Ω) : Id → E → E := ![(p.fn w).grad, (q.fn w).grad, fun _ ↦ 0]

theorem pairOp_apply (w : Ω) (m : ℝ) (δ : E) (S : Ids) (x : E) :
    op (p.pairOp q w) m δ S x = m • x + δ +
      (mask S 0 ((p.fn w).grad x) + mask S 1 ((q.fn w).grad x)) := by
  rw [op_three]
  have h : mask S 2 (0 : E) = 0 := by simp [mask]
  change _ + (_ + mask S 2 (0:E)) = _
  rw [h, add_zero]
  rfl

variable [CompleteSpace E]

theorem relative_pair {H : ℝ} (hH : 1 ≤ H)
    (half : ∀ (S : Ids) (m : ℝ) (hm : 0 < m) (δ : E),
      Halves O (scale (H * weight (mask S 0 (P/m))) (mask S 0 K) +
        scale (H * weight (mask S 1 (Q/m))) (mask S 1 D))
        fun w x ↦ x + ((p.select S 0 m hm δ).fn w).grad x +
          ((q.select S 1 m hm 0).fn w).grad x) (β : E) :
    Rel O (scale (79*H * weight P) K + scale (79*H * weight Q) D)
      fun w x ↦ x + β + ((p.fn w).grad x + (q.fn w).grad x) := by
  let L : Id → ℝ := ![P,Q,0]
  let π : Id → Bill := ![K,D,0]
  let W := fun i ↦ weight (L i)
  let Wj := fun i ↦ charge L univ i (fun m ↦ weight (L i/m))
  have hm : ∀ w, Mono (p.pairOp q w) := by
    intro w i x y
    fin_cases i
    · exact p.mono w x y
    · exact q.mono w x y
    · simp [pairOp]
  have hl : ∀ w, Lip (p.pairOp q w) L := by
    intro w i x y
    fin_cases i
    · exact p.lip w x y
    · exact q.lip w x y
    · simp [pairOp, L]
  have hp : ∀ i, 0 ≤ π i := by
    intro i
    fin_cases i
    · exact p.fee
    · exact q.fee
    · exact le_rfl
  have hn : ∀ i, 0 ≤ L i := by
    intro i
    fin_cases i
    · exact p.pos
    · exact q.pos
    · exact le_rfl
  have hr : ∀ i x, Read O (π i) (fun w ↦ p.pairOp q w i x) := by
    intro i x
    fin_cases i
    · exact p.read x
    · exact q.read x
    · exact Read.const O 0
  have hh : ∀ j δ, Halves O (quoteBill H (fun i ↦ Wj i j) π) fun w ↦
      op (p.pairOp q w) (2^j) δ (active L univ j) := by
    intro j δ
    let m := (2:ℝ)^j
    let S := active L univ j
    have hm' : 0 < m := by unfold m; positivity
    apply Halves.weaken (Halves.transfer (half S m hm' (m⁻¹ • δ)) _)
    · intro a
      change _ ≤ ∑ i, H * mask S i (weight (L i / m)) * π i a
      rw [Fin.sum_univ_three, scale_mask S 0 H _ _ weight rfl, scale_mask S 1 H _ _ weight rfl]
      simp [π, L, scale]
    · intro w r h
      rw [pairOp_apply] at h
      have hh := congrArg (fun z : E ↦ m⁻¹ • z) h
      simp only [select_grad, add_zero]
      change m⁻¹ • (m • r + δ + (mask S 0 _ + mask S 1 _)) = m⁻¹ • (0:E) at hh
      rw [smul_add, smul_add, inv_smul_smul₀ hm'.ne', smul_add, smul_zero] at hh
      convert hh using 1
      abel
  have sol := relative_budget (W := W) (w := Wj) hm hl hp hH
    (fun i ↦ scheduled_function L univ i (hn i)) (fun i ↦ weight_one (hn i)) hr hh β
  have he : quoteBill (79*H) W π =
      scale (79*H * weight P) K + scale (79*H * weight Q) D := by
    ext a
    simp [quoteBill, Fin.sum_univ_three, π, L, W, scale]
  rw [he] at sol
  intro u
  simpa only [pairOp_apply, one_smul, mask, mem_univ, if_true] using sol u

theorem relative_one (β : E) :
    Rel O (scale (79*H₁ * weight P) K) fun w x ↦ x + β + (p.fn w).grad x := by
  have h := p.relative_pair (zero O E) (H := H₁) (by norm_num [H₁])
  have hs : ∀ (S : Ids) (m : ℝ) (hm : 0 < m) (δ : E),
      Halves O (scale (H₁ * weight (mask S 0 (P/m))) (mask S 0 K) +
        scale (H₁ * weight (mask S 1 (0/m))) (mask S 1 0))
        fun w x ↦ x + ((p.select S 0 m hm δ).fn w).grad x +
          (((zero O E).select S 1 m hm 0).fn w).grad x := by
    intro S m hm δ
    apply Halves.weaken (Halves.transfer (p.select S 0 m hm δ).halve _)
    · intro a; simp [scale, mask]
    · intro w r hr
      rw [select_grad (zero O E)] at hr
      simpa [zero, zeroSmooth, mask] using hr
  have h0 (a : ℝ) : scale a 0 = 0 := by ext; simp [scale]
  simpa [h0, zero, zeroSmooth] using h hs β

end Term
end Saddle.Oracle
