import Saddle.TraceLink

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {G : Link O X Y M N c R} {p : S → Term O X P K} {q : S → Term O Y Q D}
variable [CompleteSpace X] [CompleteSpace Y] [Nonempty S]

open Saddle.Weights Finset
def Solves (O : System Ω U) (d : ℕ) : Prop :=
  ∀ {X Y S : Type} [TopologicalSpace S] [Nonempty S] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool}
    {G : Link O X Y M N c R} {p : S → Term O X P K} {q : S → Term O Y Q D},
    Linked G → Reads p → Reads q →
    1 ≤ s → 1 ≤ t → s*t = max 1 c → Valid a P K → Valid b Q D → rank s t a b ≤ d →
    Halves O (budget (factor d) P Q (coupling s t M N) K D R) (fun v ↦ G.field (p v) (q v))


namespace Linked
open Link

omit [Nonempty S] in
theorem level (hG : Linked G) (hp : Reads p) (hq : Reads q)
    (ih : Solves O d) (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s*t = max 1 c)
    (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d) :
    Stages O (fun j ↦ quoteBill (factor d) (fun i ↦ rates P Q M N c s i j) (fees K D R))
      (fun a ↦ G.components (p a) (q a)) (levels P Q M N c) univ := by
  intro j A _ _ f δ hf hd
  let m := (2:ℝ)^j
  let S := active (levels P Q M N c) univ j
  have hm : 1 ≤ m := one_le_pow₀ (by norm_num)
  have hm' : 0 < m := by linarith
  let p' := fun u ↦ (p (f u)).select S 0 m hm' (m⁻¹ • (δ u).fst)
  let q' := fun u ↦ (q (f u)).select S 1 m hm' (m⁻¹ • (δ u).snd)
  have hp' : Reads p' := (hp.pre hf).select S 0 m hm'
    (δ := fun u ↦ m⁻¹ • (δ u).fst) (by fun_prop)
  have hq' : Reads q' := (hq.pre hf).select S 1 m hm'
    (δ := fun u ↦ m⁻¹ • (δ u).snd) (by fun_prop)
  have ha' := ha.masked S 0 m
  have hb' := hb.masked S 1 m
  have hh (u : A) (w : Ω) (z : Pair X Y) (hz : Residual.op (G.components (p (f u)) (q (f u)) w) m (δ u) S z = 0) :
      z.fst + m⁻¹ • mask S 2 (G.dx w z.fst z.snd) + ((p' u).fn w).grad z.fst = 0 ∧
      z.snd + m⁻¹ • mask S 2 (G.dy w z.fst z.snd) + ((q' u).fn w).grad z.snd = 0 := by
    rw [op_eq] at hz
    unfold p' q'
    rw [Term.select_grad,Term.select_grad]
    exact ⟨unscale_zero hm' (congrArg (fun v : Pair X Y ↦ v.fst) hz),
      unscale_zero hm' (congrArg (fun v : Pair X Y ↦ v.snd) hz)⟩
  dsimp only
  rw [quote_eq]
  by_cases hg : 2 ∈ S
  · obtain ⟨hl,hu,he,hls,hut⟩ := factors hs ht hst hm
    have hr' := (rank_mono (a' := a) (b' := b) hls hut id id).trans hr
    rw [show mask S 2 R = R by simp [mask,hg]]
    apply (ih (hG.divide m hm') hp' hq' hl hu he ha' hb' hr').transfer
    intro u w z hz
    obtain ⟨h1,h2⟩ := hh u w z hz
    rw [show mask S 2 (G.dx w z.fst z.snd) = _ from if_pos hg] at h1
    rw [show mask S 2 (G.dy w z.fst z.snd) = _ from if_pos hg] at h2
    apply same_pair
    · change z.fst + (m⁻¹ • G.dx w z.fst z.snd + 0) + _ = 0
      rw [add_zero]; exact h1
    · change z.snd + (m⁻¹ • G.dy w z.fst z.snd + 0) + _ = 0
      rw [add_zero]; exact h2
  · have hr' := (rank_mono (a' := a) (b' := b) hs ht id id).trans hr
    have bz (l : ℝ) : scale l (0:Bill) = 0 := by ext; simp [scale]
    rw [show mask S 2 R = 0 by simp [mask,hg]]
    have h := ih (Linked.zero O X Y) hp' hq' le_rfl le_rfl (by norm_num) ha' hb' hr'
    simp only [budget, bz, add_zero] at h ⊢
    apply h.transfer
    intro u w z hz
    obtain ⟨h1,h2⟩ := hh u w z hz
    rw [show mask S 2 (G.dx w z.fst z.snd) = 0 from if_neg hg, smul_zero] at h1
    rw [show mask S 2 (G.dy w z.fst z.snd) = 0 from if_neg hg, smul_zero] at h2
    exact same_pair h1 h2


theorem inner (hG : Linked G) (hp' : Reads p) (hq' : Reads q)
    (ih : Solves O d) (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s*t = max 1 c)
    (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d)
    {β : S → Pair X Y} (hβ : Continuous β) :
    Rel O (budget (79*factor d) P Q (coupling s t M N) K D R)
      fun a w z ↦ G.field (p a) (q a) w z + β a := by
  obtain ⟨a₀⟩ := ‹Nonempty S›
  have hp : ∀ i, 0 ≤ fees K D R i := by
    intro i
    fin_cases i
    · exact (p a₀).fee
    · exact (q a₀).fee
    · exact (G.left 0).fee
  have hw : ∀ i, 1 ≤ fullRates P Q M N s t i := by
    intro i
    fin_cases i
    · exact weight_one (p a₀).pos
    · exact weight_one (q a₀).pos
    · exact coupling_one hs ht
  have h := relative_budget (I := univ) (fun a ↦ G.mono (p a) (q a))
    (fun a ↦ G.lip (p a) (q a)) hp (factor_one d)
    (rates_bound (p a₀).pos (q a₀).pos (G.left 0).pos (G.right 0).pos hs ht hst) hw
    (hG.reads hp' hq') (hG.level hp' hq' ih hs ht hst ha hb hr) hβ
  have he : quoteBill (79*factor d) (fullRates P Q M N s t) (fees K D R) =
      budget (79*factor d) P Q (coupling s t M N) K D R := by
    ext; simp [quoteBill, Fin.sum_univ_three, budget, scale, fees, fullRates]
  simpa only [Rel, he, shifted] using h


end Linked

end Saddle.Oracle.Trace

