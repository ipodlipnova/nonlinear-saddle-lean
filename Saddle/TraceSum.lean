import Saddle.TracePair
import Saddle.SmallCross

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

theorem inner_sum (hq : Reads q) (B : ℝ) (hB : 0 < B) {h g : S → E}
    (hh : Continuous h) (hg : Continuous g) :
    Gets O (scale (79*H₁*weight ((1+Q)/B)) D) fun a w y ↦
      ‖y + g a + ((q a).fn w).grad y + B • (y-h a)‖ ≤ B/16 * ‖y-h a‖ := by
  apply (((hq.ridge.divide B hB (δ := fun _ ↦ 0) continuous_const).relative_one
    (β := fun a ↦ B⁻¹ • g a - h a) (by fun_prop)).start hh).post
  intro a w y hv
  apply multiply_residual hB hv
  change B • (y + (B⁻¹ • g a - h a) + (B⁻¹ • (y + ((q a).fn w).grad y) + 0)) = _
  rw [add_zero, smul_add, smul_add, smul_sub, smul_inv_smul₀ hB.ne',
    smul_inv_smul₀ hB.ne', smul_sub]
  abel

theorem sum_step (hp : Reads p) (hq : Reads q) (B : ℝ) (hB : 0 < B) (j : ℕ)
    {s : S → E × E} (hs : Continuous s) :
    Gets O (K + (scale (79*H₁*weight ((1+Q)/B)) D + D)) fun a w (t : E × E) ↦
      SumStep ((p a).fn w) ((q a).fn w) B (mass (j+1)) (j+1:ℝ)
        (s a).1 (s a).2 t.1 t.2 := by
  let i := (j+1 : ℝ)
  let A := mass (j+1)
  let h := fun a ↦ A⁻¹ • ((A-i) • (s a).1 + i • (s a).2)
  have hc : Continuous h := by unfold h; fun_prop
  have hA : 0 < A := by simp only [A, mass, Nat.cast_succ]; positivity
  apply Gets.bind (hp.get continuous_id hc)
  apply ((hq.pre (continuous_fst (Y := E))).inner_sum B hB
    (hc.comp continuous_fst) continuous_snd).bind
  apply Gets.map (hq.get (continuous_fst (X := S) (Y := E) |>.comp
    (continuous_fst (Y := E))) continuous_snd)
    (fun x ↦ (x.1.2, (s x.1.1.1).2 - (2*B)⁻¹ • (i • (x.1.2 + x.1.1.2 + x.2)))) (by fun_prop)
  rintro ⟨⟨a,g⟩,y⟩ w d hd hr hg
  dsimp only [Function.comp_apply,id] at *
  subst d
  subst g
  refine ⟨h a, y + ((p a).fn w).grad (h a) + ((q a).fn w).grad y, ?_, rfl, hr, ?_⟩
  · exact smul_inv_smul₀ hA.ne' _
  · rw [sub_sub_cancel, smul_inv_smul₀ (by positivity)]

theorem two_ordered (hp : Reads p) (hq : Reads q) (hpq : P ≤ Q) :
    Halves O (scale (H₂*weight P) K + scale (H₂*weight Q) D)
      fun a w x ↦ x + ((p a).fn w).grad x + ((q a).fn w).grad x := by
  obtain ⟨a₀⟩ := ‹Nonempty S›
  let n := weight P
  let B := 64*n^2
  have hn : 1 ≤ n := weight_one (p a₀).pos
  have hB : 0 < B := by unfold B; exact mul_pos (by norm_num) (pow_pos (by linarith) _)
  let T := fun (j : ℕ) (a : S × E) (w : Ω) (s t : E × E) ↦
    SumStep ((p a.1).fn w) ((q a.1).fn w) B (mass (j+1)) (j+1:ℝ) s.1 s.2 t.1 t.2
  have f : Continuous (fun x : (S × E) × (E × E) ↦ x.1.1) := by fun_prop
  have h := Gets.loop (s := fun x : S × E ↦ (x.2,x.2)) (by fun_prop) (steps n) T
    (fun j _ ↦ (hp.pre f).sum_step (hq.pre f) B hB j continuous_snd)
  apply Gets.weaken (b := scale (steps n) (K + (scale (79*H₁*weight ((1+Q)/B)) D + D)))
  · apply h.map (fun x ↦ x.2.1) (by fun_prop)
    rintro ⟨a,u⟩ w t ⟨z,hz,hk,ht⟩ r hr
    dsimp only at *
    have hs : r + ((q a).fn w).grad r = -((p a).fn w).grad r := by
      apply eq_neg_of_add_eq_zero_left
      rw [add_right_comm]; exact hr
    have hc := sum_contraction (k := steps n) ((p a).fn w) ((q a).fn w) r hs
      (fun j ↦ (z j).1) (fun j ↦ (z j).2) (by simp [hz]) hB
      (by rw [(p a).level]; unfold B n weight
          rw [Real.sq_sqrt (by linarith [(p a₀).pos] : 0 ≤ 1+P)]; linarith)
      (Nat.le_ceil _) ht
    simpa only [hk, hz] using hc
  · intro a
    have h1 : (steps n : ℝ) ≤ H₂ * weight P := by
      apply (one_function (p a₀).pos).trans
      exact mul_le_mul_of_nonneg_right (by norm_num [H₁,H₂]) (by unfold weight; positivity)
    have h2 : (steps n : ℝ) * (79*H₁*weight ((1+Q)/B)+1) ≤ H₂ * weight Q :=
      (two_functions (p a₀).pos hpq rfl).2
    simp only [scale, Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ K a from (p a₀).fee a),
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ D a from (q a₀).fee a)]


theorem two (hp : Reads p) (hq : Reads q) :
    Halves O (scale (H₂*weight P) K + scale (H₂*weight Q) D)
      fun a w x ↦ x + ((p a).fn w).grad x + ((q a).fn w).grad x := by
  rcases le_total P Q with h|h
  · exact hp.two_ordered hq h
  · rw [add_comm]
    apply (hq.two_ordered hp h).transfer
    intro a w r hr
    rw [add_right_comm]; exact hr

theorem relative_two (hp : Reads p) (hq : Reads q) {β : S → E} (hb : Continuous β) :
    Rel O (scale (79*H₂*weight P) K + scale (79*H₂*weight Q) D)
      fun a w x ↦ x + β a + (((p a).fn w).grad x + ((q a).fn w).grad x) := by
  apply hp.relative_pair hq (by norm_num [H₂]) _ hb
  intro I m hm A _ _ f δ hf hd
  exact ((hp.pre hf).select I 0 m hm hd).two
    ((hq.pre hf).select I 1 m hm (δ := fun _ ↦ 0) continuous_const)

theorem slice (hp : Reads p) (hq : Reads q) {u : S → E} (hu : Continuous u) :
    Gets O (sliceBill P Q K D) fun a w x ↦
      ‖x + ((q a).fn w).grad x + ((p a).fn w).grad x + (8:ℝ) • (x-u a)‖ ≤
        9/16 * ‖x-u a‖ := by
  apply (((hp.divide 9 (by norm_num) (δ := fun _ ↦ 0) continuous_const).relative_two
    (hq.divide 9 (by norm_num) (δ := fun _ ↦ 0) continuous_const)
    (β := fun a ↦ (-(8/9):ℝ) • u a) (by fun_prop)).start hu).post
  intro a w x hx
  apply multiply_residual (by norm_num : (0:ℝ)<9) hx
  simp only [Term.divide, add_zero]
  module

end Reads

end Saddle.Oracle.Trace

