import Saddle.TraceTerms

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : S → Term O E P K} {q : S → Term O E Q D}
variable [CompleteSpace E] [Nonempty S]
namespace Reads
open Saddle.Residual Saddle.Weights Finset Term

theorem relative_pair (hp' : Reads p) (hq' : Reads q) {H : ℝ} (hH : 1 ≤ H)
    (half : ∀ (I : Ids) (m : ℝ) (hm : 0 < m) {A : Type} [TopologicalSpace A] [Nonempty A]
      {f : A → S} {δ : A → E}, Continuous f → Continuous δ →
      Halves O (scale (H * weight (mask I 0 (P/m))) (mask I 0 K) +
        scale (H * weight (mask I 1 (Q/m))) (mask I 1 D))
        fun a w x ↦ x + (((p (f a)).select I 0 m hm (δ a)).fn w).grad x +
          (((q (f a)).select I 1 m hm 0).fn w).grad x) {β : S → E} (hb : Continuous β) :
    Rel O (scale (79*H * weight P) K + scale (79*H * weight Q) D)
      fun a w x ↦ x + β a + (((p a).fn w).grad x + ((q a).fn w).grad x) := by
  obtain ⟨a₀⟩ := ‹Nonempty S›
  let L : Id → ℝ := ![P,Q,0]
  let π : Id → Bill := ![K,D,0]
  let W := fun i ↦ weight (L i)
  let Wj := fun i ↦ charge L univ i (fun m ↦ weight (L i/m))
  have hm : ∀ a w, Mono ((p a).pairOp (q a) w) := by
    intro a w i x y
    fin_cases i
    · exact (p a).mono w x y
    · exact (q a).mono w x y
    · simp [pairOp]
  have hl : ∀ a w, Lip ((p a).pairOp (q a) w) L := by
    intro a w i x y
    fin_cases i
    · exact (p a).lip w x y
    · exact (q a).lip w x y
    · simp [pairOp, L]
  have hp : ∀ i, 0 ≤ π i := by
    intro i
    fin_cases i
    · exact (p a₀).fee
    · exact (q a₀).fee
    · exact le_rfl
  have hn : ∀ i, 0 ≤ L i := by
    intro i
    fin_cases i
    · exact (p a₀).pos
    · exact (q a₀).pos
    · exact le_rfl
  let C := fun a ↦ (p a).pairOp (q a)
  have hr : Access O π C := by
    intro i A _ _ f z hf hz
    fin_cases i
    · exact hp'.get hf hz
    · exact hq'.get hf hz
    · exact Read.free O (v := fun _ : A ↦ (0:E)) continuous_const
  have hh : Stages O (fun j ↦ quoteBill H (fun i ↦ Wj i j) π) C L univ := by
    intro j A _ _ f δ hf hd
    let m := (2:ℝ)^j
    let I := active L univ j
    have hm' : 0 < m := by unfold m; positivity
    apply Halves.weaken (Halves.transfer (half I m hm' hf
      (δ := fun a ↦ m⁻¹ • δ a) (by fun_prop)) _)
    · intro a
      change _ ≤ ∑ i, H * mask I i (weight (L i / m)) * π i a
      rw [Fin.sum_univ_three, scale_mask I 0 H _ _ weight rfl, scale_mask I 1 H _ _ weight rfl]
      simp [π, L, scale]
    · intro a w r h
      unfold C at h
      rw [pairOp_apply] at h
      have hh := congrArg (fun z : E ↦ m⁻¹ • z) h
      simp only [select_grad, add_zero]
      change m⁻¹ • (m • r + δ a + (mask I 0 _ + mask I 1 _)) = m⁻¹ • (0:E) at hh
      rw [smul_add, smul_add, inv_smul_smul₀ hm'.ne', smul_add, smul_zero] at hh
      convert hh using 1
      abel
  have sol := relative_budget (W := W) (w := Wj) hm hl hp hH
    (fun i ↦ scheduled_function L univ i (hn i)) (fun i ↦ weight_one (hn i)) hr hh hb
  have he : quoteBill (79*H) W π =
      scale (79*H * weight P) K + scale (79*H * weight Q) D := by
    ext a
    simp [quoteBill, Fin.sum_univ_three, π, L, W, scale]
  rw [he] at sol
  simpa only [Rel, pairOp_apply, one_smul, mask, mem_univ, if_true] using sol

theorem relative_one (hp : Reads p) {β : S → E} (hb : Continuous β) :
    Rel O (scale (79*H₁ * weight P) K) fun a w x ↦ x + β a + ((p a).fn w).grad x := by
  have h0 (a : ℝ) : scale a 0 = 0 := by ext; simp [scale]
  suffices hh : Rel O (scale (79*H₁ * weight P) K + scale (79*H₁ * weight 0) 0)
      (fun a w x ↦ x + β a + (((p a).fn w).grad x + ((Term.zero O E).fn w).grad x)) by
    simpa [h0, Term.zero, zeroSmooth] using hh
  apply hp.relative_pair (Reads.zero O E) (by norm_num [H₁]) _ hb
  intro I m hm A _ _ f δ hf hd
  apply Halves.weaken (Halves.transfer ((hp.pre hf).select I 0 m hm hd).halve _)
  · intro a; simp [scale, mask]
  · intro a w r hr
    rw [select_grad (Term.zero O E)] at hr
    simpa [Term.zero, zeroSmooth, mask] using hr

end Reads

end Saddle.Oracle.Trace

