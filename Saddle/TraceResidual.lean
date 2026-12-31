import Saddle.TracePlan

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}

open Finset Saddle.Residual Saddle.Weights
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {F : S → Ω → E → E}

def Halves (O : System Ω U) (K : Bill) (F : S → Ω → E → E) : Prop :=
  Gets O K fun a : S × E ↦ fun w b ↦ ∀ r, F a.1 w r = 0 → ‖b-r‖ ≤ ‖a.2-r‖ / 2

def Rel (O : System Ω U) (K : Bill) (F : S → Ω → E → E) : Prop :=
  Gets O K fun a : S × E ↦ fun w v ↦ ‖F a.1 w v‖ ≤ 1/16 * ‖v-a.2‖

omit [InnerProductSpace ℝ E] in
theorem Halves.repeat (h : Halves O K F) {u : S → E} (hu : Continuous u) (n : ℕ) :
    Gets O (scale n K) fun a w b ↦ ∀ r, F a w r = 0 → 2^n * ‖b-r‖ ≤ ‖u a-r‖ := by
  induction n with
  | zero =>
    have he : scale (↑(0:ℕ)) K = 0 := by ext; simp [scale]
    rw [he]
    exact Gets.pure u hu fun _ _ _ _ ↦ by simp
  | succ n ih =>
    have he : scale (↑(n+1:ℕ)) K = scale n K + K := by ext; simp [scale, add_mul]
    rw [he]
    apply ih.bind
    apply Gets.post h
    rintro ⟨a,b⟩ w v hv hb r hr
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show 2 * ‖v-r‖ ≤ ‖b-r‖ by linarith [hv r hr])
      (by positivity : 0 ≤ (2:ℝ)^n)).trans (hb r hr)

omit [InnerProductSpace ℝ E] in
theorem Halves.weaken (h : Halves O K F) (hk : K ≤ D) : Halves O D F := Gets.weaken h hk

omit [InnerProductSpace ℝ E] in
theorem Halves.transfer {G : S → Ω → E → E} (h : Halves O K F)
    (he : ∀ a w r, G a w r = 0 → F a w r = 0) : Halves O K G :=
  Gets.post h fun a w _ hx r hr ↦ hx r (he a.1 w r hr)

omit [InnerProductSpace ℝ E] in
theorem Rel.start (h : Rel O K F) {u : S → E} (hu : Continuous u) :
    Gets O K fun a w v ↦ ‖F a w v‖ ≤ 1/16 * ‖v-u a‖ :=
  Gets.pre h (continuous_id.prodMk hu)

variable [CompleteSpace E] [Nonempty S]
variable {C : S → Ω → Id → E → E} {L : Id → ℝ} {π : Id → Bill} {B : ℕ → Bill} {I : Ids}

def Access (O : System Ω U) (π : Id → Bill) (C : S → Ω → Id → E → E) :=
  ∀ (i : Id) {A : Type} [TopologicalSpace A] [Nonempty A] {f : A → S} {z : A → E},
    Continuous f → Continuous z → Read O (π i) (fun a w ↦ C (f a) w i (z a))

def Stages (O : System Ω U) (B : ℕ → Bill) (C : S → Ω → Id → E → E) (L : Id → ℝ) (I : Ids) :=
  ∀ (j : ℕ) {A : Type} [TopologicalSpace A] [Nonempty A] {f : A → S} {β : A → E},
    Continuous f → Continuous β →
    Halves O (B j) fun a w ↦ op (C (f a) w) (2^j) (β a) (active L I j)

omit [Nonempty S] in
theorem certify (hm : ∀ a w, Mono (C a w)) (hl : ∀ a w, Lip (C a w) L)
    (read : Access O π C) (half : Stages O B C L I)
    (j n : ℕ) [Nonempty T] {f : T → S} {β u : T → E} (hg : Continuous f)
    (hb : Continuous β) (hu : Continuous u) (hf : Enough L n (2^j) (active L I j)) :
    Gets O (∑ k ∈ range n, stage L I π B (j+k)) fun a w v ↦ ∀ r,
      op (C (f a) w) (2^j) (β a) (active L I j) r = 0 →
      Certificate (C (f a) w) (2^j) (β a) (active L I j) (u a) r v := by
  induction n generalizing T j with
  | zero =>
    have he : active L I j = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun a ha ↦ (Nat.lt_irrefl 0) (hf a ha).1
    rw [range_zero, sum_empty]
    simp only [he]
    exact Gets.pure (fun a ↦ -((2:ℝ)^j)⁻¹ • β a) (by fun_prop)
      fun a w r hr ↦ Residual.empty _ (hm (f a) w) _ (by positivity) _ _ r hr
  | succ n ih =>
    rw [range_head, stage, add_assoc]
    apply ((half j hg hb).repeat hu 13).bind
    let J := cut L (2^j) (active L I j)
    have hread : Read O (∑ i ∈ J, π i) (fun x : T × E ↦ fun w ↦
        shift (C (f x.1) w) (2^j) (β x.1) J x.2) :=
      (Read.sum J π (fun x : T × E ↦ fun w i ↦ C (f x.1) w i x.2)
        (fun i ↦ read i (hg.comp continuous_fst) continuous_snd)).map
        (fun x ↦ β x.1.1 - (2:ℝ)^j • x.1.2 + x.2) (by fun_prop)
    apply Gets.bind hread
    have hn : Enough L n (2^(j+1)) (active L I (j+1)) := by
      rw [active, pow_succ']
      exact enough_next L n _ _ hf
    apply (ih (j+1) (f := fun x : (T × E) × E ↦ f x.1.1) (by fun_prop)
      continuous_snd continuous_fst.snd hn).post
    rintro ⟨⟨a,b⟩,δ⟩ w v hv hδ hnear r hr
    dsimp only at *
    subst δ
    rw [active, pow_succ'] at hv
    obtain ⟨r',hr'⟩ := hasRoots _ L (hm (f a) w) (hl (f a) w) (2*2^j) (by positivity)
      (shift (C (f a) w) (2^j) (β a) J b) (active L I j \ J)
    apply Residual.step _ L (hm (f a) w) (hl (f a) w) _ (by positivity) (β a) _
      (u a) r b r' v hr hr'
    · simpa only [show (2:ℝ)^13 = 8192 by norm_num] using hnear r hr
    · exact hv r' hr'

theorem relative_budget {H : ℝ} {w : Id → ℕ → ℝ} {W : Id → ℝ}
    (hm : ∀ a x, Mono (C a x)) (hl : ∀ a x, Lip (C a x) L) (hp : ∀ i, 0 ≤ π i)
    (hH : 1 ≤ H) (hw : ∀ i, Envelope (W i) (w i)) (hW : ∀ i, 1 ≤ W i)
    (read : Access O π C) (half : Stages O (fun j ↦ quoteBill H (fun i ↦ w i j) π) C L I)
    {β : S → E} (hb : Continuous β) :
    Rel O (quoteBill (79*H) W π) (fun a x ↦ op (C a x) 1 (β a) I) := by
  have hf : Enough L (fuel L) (2^0) (active L I 0) := by
    simpa [active] using fuel_enough L I
  have h := certify hm hl read half 0 _ (continuous_fst (X := S) (Y := E))
    (hb.comp continuous_fst) continuous_snd hf
  simp only [zero_add, active, pow_zero] at h
  apply (h.weaken (stages_le L I hp hH hw hW _)).post
  rintro ⟨a,u⟩ x v hv
  obtain ⟨r, hr⟩ := hasRoots _ L (hm a x) (hl a x) 1 one_pos (β a) I
  obtain ⟨ha, he⟩ := hv r hr
  have ht := tri u v r
  rw [norm_sub_rev u v] at ht
  dsimp only [Function.comp_apply] at *
  linarith only [ht, ha, he, norm_nonneg (u-r)]

end Saddle.Oracle.Trace

