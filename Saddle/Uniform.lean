import Saddle.Outer

/-! Joint adaptive upper bound in normalized coordinates. The induction parameter
is at most four. The program and its restart policy do not depend on the instance. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Real
variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}

namespace Link
variable (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D)

theorem exchange (H W : ℝ) (h : Halves O (budget H Q P W D K R) (G.swap.field q p)) :
    Halves O (budget H P Q W K D R) (G.field p q) := by
  intro u
  have he : budget H P Q W K D R = budget H Q P W D K R := by
    unfold budget; rw [add_comm (scale _ K)]
  rw [he]
  apply (h (pair u.snd u.fst)).map (fun v ↦ pair v.snd v.fst)
  intro w v hv r hr
  have hroot : G.swap.field q p w (pair r.snd r.fst) = 0 := by
    exact same_pair (congrArg (fun z : Pair X Y ↦ z.snd) hr)
      (congrArg (fun z : Pair X Y ↦ z.fst) hr)
  have h' := hv _ hroot
  simp only [WithLp.prod_norm_eq_of_L2] at h' ⊢
  change √(‖v.fst-r.snd‖^2 + ‖v.snd-r.fst‖^2) ≤
    √(‖u.snd-r.snd‖^2 + ‖u.fst-r.fst‖^2)/2 at h'
  rw [add_comm,add_comm (‖u.snd-r.snd‖^2)] at h'
  exact h'

variable [CompleteSpace X] [CompleteSpace Y]

theorem low (hc : c ≤ 1) (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s*t = max 1 c) (d : ℕ) :
    Halves O (budget (factor d) P Q (coupling s t M N) K D R) (G.field p q) := by
  rw [max_eq_left hc] at hst
  have es : s = 1 := le_antisymm
    ((le_mul_of_one_le_right (zero_le_one.trans hs) ht).trans_eq hst) hs
  have et : t = 1 := by rw [es, one_mul] at hst; exact hst
  rw [es,et]
  exact (G.small p q hc).weaken (budget_mono p.fee q.fee (G.left 0).fee
    (zero_le_one.trans (coupling_one le_rfl le_rfl)) P Q
    (by simpa [factor] using factor_mono (Nat.zero_le d)))

theorem large (ih : Solves O d) (hc : 1 < c) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s*t = max 1 c) (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d+1) :
    Halves O (budget (factor (d+1)) P Q (coupling s t M N) K D R) (G.field p q) := by
  rw [max_eq_right hc.le] at hst
  rcases ht.eq_or_lt with he|hu
  · have hs' : 1 < s := by rw [← he, mul_one] at hst; exact hst.symm ▸ hc
    have h := G.swap.oriented q p ih ht hs' ((mul_comm t s).trans hst)
      hb ha ((rank_swap s t a b).le.trans hr)
    rw [Budgets.swap] at h
    exact G.exchange p q _ _ h
  · exact G.oriented p q ih hs hu hst ha hb hr

end Link

theorem solve_all (O : System Ω U) (d : ℕ) : Solves O d := by
  induction d with
  | zero =>
    intro X Y _ _ _ _ _ _ K D R P Q M N c s t a b G p q hs ht hst ha hb hr
    by_cases hc : c ≤ 1
    · exact G.low p q hc hs ht hst 0
    have h : 1 < s ∨ 1 < t := by
      by_contra! h
      rw [le_antisymm h.1 hs, le_antisymm h.2 ht, one_mul, max_eq_right (by linarith)] at hst
      linarith
    rcases h with h|h <;> simp [rank, flag, h] at hr
  | succ d ih =>
    intro X Y _ _ _ _ _ _ K D R P Q M N c s t a b G p q hs ht hst ha hb hr
    rcases le_or_gt c 1 with hc|hc
    · exact G.low p q hc hs ht hst _
    · exact G.large p q ih hc hs ht hst ha hb hr

theorem Link.uniform [CompleteSpace X] [CompleteSpace Y]
    (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D) :
    Halves O (budget (factor 4) P Q (3 * target M N c) K D R) (G.field p q) := by
  obtain ⟨hs,ht,hst,hw⟩ := optimize (G.left 0).pos (G.right 0).pos G.pos
  have ha : Valid true P K := by simp [Valid]
  have hb : Valid true Q D := by simp [Valid]
  apply (solve_all O 4 G p q hs ht hst ha hb (rank_le_four _ _ _ _)).weaken
  intro j
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (zero_le_one.trans (factor_one 4))) ((G.left 0).fee j))

theorem Halves.accuracy {E : Type} [NormedAddCommGroup E] {F : Ω → E → E}
    (h : Halves O K F) {ε : ℝ} (hε : 0 < ε) (u : E) :
    Gets O (scale (restarts ε) K) fun w v ↦ ∀ r, F w r = 0 → ‖v-r‖ ≤ ε*‖u-r‖ := by
  apply (h.repeat u (restarts ε)).post
  intro w v hv r hr
  have hlog := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (show 0 < 1 / ε by positivity)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast] at hlog
  have h' := (mul_le_mul_of_nonneg_right hlog (norm_nonneg (v-r))).trans (hv r hr)
  rw [one_div, inv_mul_le_iff₀ hε] at h'
  exact h'

end Saddle.Oracle
