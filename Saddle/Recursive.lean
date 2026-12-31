import Saddle.Fields

/-! Lifting the induction hypothesis through every regularization level. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy Saddle.Budgets Saddle.Weights Finset

variable {Ω U X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}

def Valid (a : Bool) (P : ℝ) (K : Bill) := a = false → P = 0 ∧ K = 0

def Solves (O : System Ω U) (d : ℕ) : Prop :=
  ∀ {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool}
    (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D),
    1 ≤ s → 1 ≤ t → s*t = max 1 c → Valid a P K → Valid b Q D → rank s t a b ≤ d →
    Halves O (budget (factor d) P Q (coupling s t M N) K D R) (G.field p q)

theorem Valid.masked (h : Valid a P K) (S : Residual.Ids) (i : Id) (m : ℝ) :
    Valid a (mask S i (P/m)) (mask S i K) := by
  intro ha
  obtain ⟨hp,hk⟩ := h ha
  simp [mask,hp,hk]

theorem unscale_zero {m : ℝ} {x δ g h : X} (hm : 0 < m)
    (he : m • x + δ + (g + h) = 0) :
    x + m⁻¹ • h + (m⁻¹ • g + m⁻¹ • δ) = 0 := by
  have hh := congrArg (fun z : X ↦ m⁻¹ • z) he
  simp only [smul_add, inv_smul_smul₀ hm.ne', smul_zero] at hh
  convert hh using 1
  abel

def stageRates (P Q M N c s : ℝ) (i : Id) (m : ℝ) : ℝ :=
  ![weight (P/m), weight (Q/m), coupling (left s c m) (right s c m) (M/m) (N/m)] i

def rates (P Q M N c s : ℝ) (i : Id) :=
  charge (levels P Q M N c) univ i (stageRates P Q M N c s i)

def fullRates (P Q M N s t : ℝ) : Id → ℝ := ![weight P,weight Q,coupling s t M N]

theorem rates_bound (hp : 0 ≤ P) (hq : 0 ≤ Q) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s*t = max 1 c) (i : Id) :
    Envelope (fullRates P Q M N s t i) (rates P Q M N c s i) := by
  let L := levels P Q M N c
  fin_cases i
  · exact scheduled_function L univ 0 hp
  · exact scheduled_function L univ 1 hq
  · exact scheduled_coupling L univ 2 hm hn hs ht hst rfl

theorem quote_eq (H : ℝ) (j : ℕ) :
    let S := active (levels P Q M N c) univ j
    let m := (2:ℝ)^j
    quoteBill H (fun i ↦ rates P Q M N c s i j) (fees K D R) =
      budget H (mask S 0 (P/m)) (mask S 1 (Q/m))
        (coupling (left s c m) (right s c m) (M/m) (N/m))
        (mask S 0 K) (mask S 1 D) (mask S 2 R) := by
  intro S m
  ext i
  change (∑ a, H * mask S a (stageRates P Q M N c s a m) * fees K D R a i) = _
  rw [Fin.sum_univ_three]
  change H * mask S 0 (weight (P/m)) * K i + H * mask S 1 (weight (Q/m)) * D i +
    H * mask S 2 _ * R i = _
  rw [scale_mask S 0 H _ _ weight rfl, scale_mask S 1 H _ _ weight rfl]
  by_cases hg : 2 ∈ S <;> simp [budget, scale, mask, hg, stageRates]

namespace Link
variable [CompleteSpace X] [CompleteSpace Y]
    (G : Link O X Y M N c R) (p : Term O X P K) (q : Term O Y Q D)

theorem level (ih : Solves O d) (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s*t = max 1 c)
    (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d)
    (j : ℕ) (δ : Pair X Y) :
    Halves O (quoteBill (factor d) (fun i ↦ rates P Q M N c s i j) (fees K D R))
    fun w ↦ Residual.op (G.components p q w) (2^j) δ (active (levels P Q M N c) univ j) := by
  let m := (2:ℝ)^j
  let S := active (levels P Q M N c) univ j
  have hm : 1 ≤ m := one_le_pow₀ (by norm_num)
  have hm' : 0 < m := by linarith
  let p' := p.select S 0 m hm' (m⁻¹ • δ.fst)
  let q' := q.select S 1 m hm' (m⁻¹ • δ.snd)
  have ha' := ha.masked S 0 m
  have hb' := hb.masked S 1 m
  have hh (w : Ω) (z : Pair X Y) (hz : Residual.op (G.components p q w) m δ S z = 0) :
      z.fst + m⁻¹ • mask S 2 (G.dx w z.fst z.snd) + (p'.fn w).grad z.fst = 0 ∧
      z.snd + m⁻¹ • mask S 2 (G.dy w z.fst z.snd) + (q'.fn w).grad z.snd = 0 := by
    rw [op_eq] at hz
    unfold p' q'
    rw [Term.select_grad,Term.select_grad]
    exact ⟨unscale_zero hm' (congrArg (fun v : Pair X Y ↦ v.fst) hz),
      unscale_zero hm' (congrArg (fun v : Pair X Y ↦ v.snd) hz)⟩
  rw [quote_eq]
  by_cases hg : 2 ∈ S
  · obtain ⟨hl,hu,he,hls,hut⟩ := factors hs ht hst hm
    have hr' := (rank_mono (a' := a) (b' := b) hls hut id id).trans hr
    rw [show mask S 2 R = R by simp [mask,hg]]
    apply (ih (G.divide m hm') p' q' hl hu he ha' hb' hr').transfer
    intro w z hz
    obtain ⟨h1,h2⟩ := hh w z hz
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
    have h := ih (zero O X Y) p' q' le_rfl le_rfl (by norm_num) ha' hb' hr'
    simp only [budget, bz, add_zero] at h ⊢
    apply h.transfer
    intro w z hz
    obtain ⟨h1,h2⟩ := hh w z hz
    rw [show mask S 2 (G.dx w z.fst z.snd) = 0 from if_neg hg, smul_zero] at h1
    rw [show mask S 2 (G.dy w z.fst z.snd) = 0 from if_neg hg, smul_zero] at h2
    exact same_pair h1 h2

theorem inner (ih : Solves O d) (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s*t = max 1 c)
    (ha : Valid a P K) (hb : Valid b Q D) (hr : rank s t a b ≤ d) (β : Pair X Y) :
    Rel O (budget (79*factor d) P Q (coupling s t M N) K D R)
      fun w z ↦ G.field p q w z + β := by
  have hp : ∀ i, 0 ≤ fees K D R i := by
    intro i
    fin_cases i
    · exact p.fee
    · exact q.fee
    · exact (G.left 0).fee
  have hw : ∀ i, 1 ≤ fullRates P Q M N s t i := by
    intro i
    fin_cases i
    · exact weight_one p.pos
    · exact weight_one q.pos
    · exact coupling_one hs ht
  have h := relative_budget (I := univ) (G.mono p q) (G.lip p q) hp (factor_one d)
    (rates_bound p.pos q.pos (G.left 0).pos (G.right 0).pos hs ht hst) hw
    (G.reads p q) (G.level p q ih hs ht hst ha hb hr) β
  intro u
  have he : quoteBill (79*factor d) (fullRates P Q M N s t) (fees K D R) =
      budget (79*factor d) P Q (coupling s t M N) K D R := by
    ext; simp [quoteBill, Fin.sum_univ_three, budget, scale, fees, fullRates]
  simpa only [he, shifted] using h u

end Link
end Saddle.Oracle
