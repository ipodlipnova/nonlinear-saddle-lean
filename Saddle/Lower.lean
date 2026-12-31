import Saddle.Adversary
import Saddle.Emulation

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

open Saddle.Oracle Saddle.Resisting Saddle.Normalization
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {B : Shape} {μ ν L H : ℝ} {F : E → E → ℝ} {g h : E → E → E}


/-- Replay the answers in chronological order. A terminated plan remains terminated. -/
abbrev Tree (E : Type) := Plan (Point E) (Point E)
def step (v : Point E) : Tree E → Tree E
  | .done z => .done z
  | .ask _ _ next => next v

def resume (p : Tree E) : History E → Tree E
  | [] => p
  | r :: rs => step r.2.2 (resume p rs)

def nextQuery : Tree E → Point E
  | .done _ => 0
  | .ask _ z _ => z

def result : Tree E → Point E
  | .done z => z
  | .ask _ _ _ => 0

def remaining (p : Tree E) (w : Full E E B) (t : ℕ) :=
  resume p (observations w (nextQuery ∘ resume p) t)

theorem replay (p : Tree E) (w : Full E E B) (t : ℕ) :
    let q := remaining p w t
    q.run (fun _ ↦ w.reply) = p.run (fun _ ↦ w.reply) ∧
    q.total w.reply = p.total w.reply - t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have he : remaining p w (t+1) =
        step (w.reply (nextQuery (remaining p w t))) (remaining p w t) := rfl
    dsimp only at ih ⊢
    rw [he]
    generalize remaining p w t = q at *
    cases q <;> simp only [nextQuery,step,Plan.run,Plan.total] at ih ⊢
    all_goals exact ⟨ih.1,by omega⟩

theorem saved (p : Tree E) (w : Full E E B) {t : ℕ} (ht : p.total w.reply ≤ t) :
    (result ∘ resume p) (observations w (nextQuery ∘ resume p) t) =
      p.run (fun _ ↦ w.reply) := by
  obtain ⟨he,hc⟩ := replay p w t
  change result (remaining p w t) = _
  rw [← he]
  generalize remaining p w t = q at *
  cases q with
  | done => rfl
  | ask => simp only [Plan.total] at hc;omega

def multiplier (B : Shape) (ε : ℝ) :=
  factor (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy)) ε

/-- Fixed cap, value plus both signed partial gradients. Dimension precedes the algorithm. -/
theorem deterministic : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    ∃ T : ℕ, Full.complexity B * multiplier B ε ≤ L*((T:ℝ)+1) ∧ HardAt B ε T := by
  obtain ⟨L,hL,h⟩ := rate
  refine ⟨L,hL,?_⟩
  intro B ε he he'
  obtain ⟨T,hw,ht⟩ := h _ _ _ _ ((one_le_div B.hx).mpr B.hLx) ((one_le_div B.hy).mpr B.hLy)
    (div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy))) he he'
  exact ⟨T,ht,hw.hard he.le⟩

/-- A plan with data-dependent stopping either fails or pays the stated price. -/
theorem lower : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    ∃ d : ℕ, ∀ p : Tree (V d), ∃ (w : Full (V d) (V d) B) (r : Point (V d)),
      SaddleAt w.F r ∧
      (distance B.params (p.run (fun _ ↦ w.reply)) r ≤ ε * distance B.params 0 r →
        Full.complexity B * multiplier B ε ≤ L * p.total w.reply) := by
  obtain ⟨L,hL,h⟩ := deterministic
  refine ⟨L,hL,?_⟩
  intro B ε he he'
  obtain ⟨T,ht,d,hd⟩ := h B ε he he'
  refine ⟨d,?_⟩
  intro p
  obtain ⟨w,r,hr,hf⟩ := hd (nextQuery ∘ resume p) (result ∘ resume p)
  refine ⟨w,r,hr.unique.1,?_⟩
  intro hu
  have hc : T+1 ≤ p.total w.reply := by
    by_contra! h'
    rw [saved p w (by omega : p.total w.reply ≤ T)] at hf
    exact (not_lt_of_ge hu) hf
  exact ht.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hL.le)

def couplingCost (B : Shape) :=
  Budgets.target (B.Lx/B.μx-1) (B.Ly/B.μy-1) (B.Lxy/√(B.μx*B.μy))

/-- The lower bound charges only calls to G. There is no bound on the other counts. -/
theorem coupling_lower : ∃ L : ℝ, 0 < L ∧ ∀ (B : Shape) (ε : ℝ), 0 < ε → ε ≤ 1/2 →
    ∃ d : ℕ, ∀ p : Tree (V d), ∃ (w : Full (V d) (V d) B) (r : Point (V d)),
      let o := Instance.oracle B.params w.separate
      SaddleAt w.separate.objective r ∧
      (distance B.params (p.run o) r ≤ ε * distance B.params 0 r →
        couplingCost B * multiplier B ε ≤ L * p.count o 2) := by
  obtain ⟨L,hL,h⟩ := lower
  refine ⟨4*L,by positivity,?_⟩
  intro B ε he he'
  obtain ⟨d,hd⟩ := h B ε he he'
  refine ⟨d,?_⟩
  intro p
  obtain ⟨w,r,hr,hp⟩ := hd (p.emulate B)
  refine ⟨w,r,?_⟩
  dsimp only
  rw [w.same_objective,← (Plan.emulate_exact w p).1,← (Plan.emulate_exact w p).2]
  refine ⟨hr,?_⟩
  intro hu
  have hc := (Comparison.equivalent (sub_nonneg.mpr ((one_le_div B.hx).mpr B.hLx))
    (sub_nonneg.mpr ((one_le_div B.hy).mpr B.hLy)) (div_nonneg B.hxy (sqrt_nonneg (B.μx*B.μy)))).2
  rw [add_sub_cancel,add_sub_cancel] at hc
  have hf : 0 ≤ multiplier B ε := zero_le_one.trans (factor_bounds _ _ _ he he').1
  apply (mul_le_mul_of_nonneg_right hc hf).trans
  change 4*Full.complexity B * multiplier B ε ≤ _
  linarith only [hp hu]
end Saddle.Hard
