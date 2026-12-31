import Saddle.TraceOuter

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {G : Link O X Y M N c R} {p : S → Term O X P K} {q : S → Term O Y Q D}

open Real
namespace Linked
theorem exchange (H W : ℝ) (h : Halves O (budget H Q P W D K R) (fun v ↦ G.swap.field (q v) (p v))) :
    Halves O (budget H P Q W K D R) (fun v ↦ G.field (p v) (q v)) := by
  have he : budget H P Q W K D R = budget H Q P W D K R := by
    unfold budget; rw [add_comm (scale _ K)]
  rw [he]
  apply (Gets.pre h (f := fun x : S × Pair X Y ↦ (x.1,pair x.2.snd x.2.fst))
    (by unfold pair; fun_prop)).map (fun x ↦ pair x.2.snd x.2.fst) (by unfold pair; fun_prop)
  rintro ⟨a,u⟩ w v hv r hr
  dsimp only at *
  have hroot : G.swap.field (q a) (p a) w (pair r.snd r.fst) = 0 := by
    exact same_pair (congrArg (fun z : Pair X Y ↦ z.snd) hr)
      (congrArg (fun z : Pair X Y ↦ z.fst) hr)
  have h' := hv _ hroot
  simp only [WithLp.prod_norm_eq_of_L2] at h' ⊢
  change √(‖v.fst-r.snd‖^2 + ‖v.snd-r.fst‖^2) ≤
    √(‖u.snd-r.snd‖^2 + ‖u.fst-r.fst‖^2)/2 at h'
  rw [add_comm,add_comm (‖u.snd-r.snd‖^2)] at h'
  exact h'

variable [CompleteSpace X] [CompleteSpace Y] [Nonempty S]


theorem low (hG : Linked G) (hp : Reads p) (hq : Reads q) (hc : c ≤ 1) (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s*t = max 1 c) (d : ℕ) :
    Halves O (budget (factor d) P Q (coupling s t M N) K D R) (fun v ↦ G.field (p v) (q v)) := by
  obtain ⟨a₀⟩ := ‹Nonempty S›
  rw [max_eq_left hc] at hst
  have es : s = 1 := le_antisymm
    ((le_mul_of_one_le_right (zero_le_one.trans hs) ht).trans_eq hst) hs
  have et : t = 1 := by rw [es, one_mul] at hst; exact hst
  rw [es,et]
  exact (hG.small hp hq hc).weaken (budget_mono (p a₀).fee (q a₀).fee (G.left 0).fee
    (zero_le_one.trans (coupling_one le_rfl le_rfl)) P Q
    (by simpa [factor] using factor_mono (Nat.zero_le d)))

theorem large (hG : Linked G) (hp : Reads p) (hq : Reads q) (ih : Solves O d) (hc : 1 < c) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s*t = max 1 c) (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d+1) :
    Halves O (budget (factor (d+1)) P Q (coupling s t M N) K D R) (fun v ↦ G.field (p v) (q v)) := by
  rw [max_eq_right hc.le] at hst
  rcases ht.eq_or_lt with he|hu
  · have hs' : 1 < s := by rw [← he, mul_one] at hst; exact hst.symm ▸ hc
    have h := hG.swap.oriented hq hp ih ht hs' ((mul_comm t s).trans hst)
      hb ha ((rank_swap s t a b).le.trans hr)
    rw [Budgets.swap] at h
    exact exchange (G := G) (p := p) (q := q) _ _ h
  · exact hG.oriented hp hq ih hs hu hst ha hb hr

end Linked

theorem solve_all (O : System Ω U) (d : ℕ) : Solves O d := by
  induction d with
  | zero =>
    intro X Y S _ _ _ _ _ _ _ _ K D R P Q M N c s t a b G p q hG hp hq hs ht hst ha hb hr
    by_cases hc : c ≤ 1
    · exact hG.low hp hq hc hs ht hst 0
    have h : 1 < s ∨ 1 < t := by
      by_contra! h
      rw [le_antisymm h.1 hs, le_antisymm h.2 ht, one_mul, max_eq_right (by linarith)] at hst
      linarith
    rcases h with h|h <;> simp [rank, flag, h] at hr
  | succ d ih =>
    intro X Y S _ _ _ _ _ _ _ _ K D R P Q M N c s t a b G p q hG hp hq hs ht hst ha hb hr
    rcases le_or_gt c 1 with hc|hc
    · exact hG.low hp hq hc hs ht hst _
    · exact hG.large hp hq ih hc hs ht hst ha hb hr

theorem Linked.uniform [CompleteSpace X] [CompleteSpace Y] [Nonempty S]
    (hG : Linked G) (hp : Reads p) (hq : Reads q) :
    Halves O (budget (factor 4) P Q (3 * target M N c) K D R) (fun v ↦ G.field (p v) (q v)) := by
  obtain ⟨hs,ht,hst,hw⟩ := optimize (G.left 0).pos (G.right 0).pos G.pos
  have ha : Valid true P K := by simp [Valid]
  have hb : Valid true Q D := by simp [Valid]
  apply (solve_all O 4 hG hp hq hs ht hst ha hb (rank_le_four _ _ _ _)).weaken
  intro j
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (zero_le_one.trans (factor_one 4))) ((G.left 0).fee j))

theorem Halves.accuracy {E : Type} [NormedAddCommGroup E] {F : S → Ω → E → E}
    (h : Halves O K F) {ε : ℝ} (hε : 0 < ε) {u : S → E} (hu : Continuous u) :
    Gets O (scale (restarts ε) K) fun a w v ↦ ∀ r, F a w r = 0 → ‖v-r‖ ≤ ε*‖u a-r‖ := by
  apply (h.repeat hu (restarts ε)).post
  intro a w v hv r hr
  have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (show 0 < 1 / ε by positivity)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at hlog
  have h' := (mul_le_mul_of_nonneg_right hlog (norm_nonneg (v-r))).trans (hv r hr)
  rw [one_div, inv_mul_le_iff₀ hε] at h'
  exact h'


end Saddle.Oracle.Trace

