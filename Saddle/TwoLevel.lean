import Saddle.StochasticStage

/-!
# The two-level method with stochastic gradients (Theorem 5.4)

Stages are applied successively to the actual random outputs. Each program is
chosen before the instance, its gradient selections, samples and starting point.
The bound counts calls on the executed paths, including the products used in the
update. The two batch sizes are deterministic and can differ.
-/
noncomputable section
namespace Saddle.Stochastic
open Real Budgets Oracle Oracle.Trace Holder MeasureTheory Energy
open scoped Saddle.Oracle.Trace RealInnerProductSpace

variable {W U X Y : Type} [TopologicalSpace U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {O : System W U} {D : Bill} {M N c n R r ε : ℝ} {G : Link O X Y M N c D}
  {p q : TermData} {w : W}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Finset
open Saddle.Noisy (Tape response xQuery yQuery)
variable {f : Remainder X p} {g : Remainder Y q} {z : Pair X Y}
  {a : ℕ → Tape Ω X} {b : ℕ → Tape Ω Y}
  {P : ℕ → Program U X Y} {H : ℕ → ℕ → MeasurableSpace Ω}

def sequence (p q : TermData) (R : ℝ) (P : ℕ → Program U X Y) (o : Reply U)
    (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) (u : Ω → X × Y) : ℕ → Ω → X × Y
  | 0 => u
  | s+1 => runStage p q (rad R s) (P s) o (a s) (b s) (sequence p q R P o a b u s)

structure Samples (μ : Measure Ω) (H : ℕ → ℕ → MeasurableSpace Ω) (f : Remainder X p)
    (g : Remainder Y q) (R : ℝ) (S : ℕ) (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) : Prop where
  draws : ∀ s < S, StageDraws μ (H s) f g (rad R s) (a s) (b s)
  history : ∀ s < S, H s (steps (nScale p q (rad R s))) ≤ H (s+1) 0

theorem accuracy (hz : Solution G w f.val g.val z) (hO : ∀ i, Continuous (O w i))
    (he : 0 < ε) (hr : ε < R)
    (hP : ∀ s, Solver G (nScale p q (rad R s)) (P s))
    (hd : Samples μ H f g R (stages R ε) a b) {u : Ω → X × Y} (hi : Ok μ (H 0 0) z R u) :
    Ok μ (H (stages R ε) 0) z ε (sequence p q R P (O w) a b u (stages R ε)) := by
  have inv (s : ℕ) (hs : s ≤ stages R ε) :
      Ok μ (H s 0) z (rad R s) (sequence p q R P (O w) a b u s) := by
    induction s with
    | zero => simpa [rad, sequence] using hi
    | succ s ih =>
      have h := rad_pos (he.trans hr) s
      obtain ⟨hm,hI,hE⟩ := stage hz hO h (hP s) (hd.draws s hs) (ih (by omega))
      rw [sequence, rad_succ]
      exact ⟨hm.mono (hd.history s hs), hI, hE.trans (by linarith)⟩
  obtain ⟨hm,hI,hE⟩ := inv _ le_rfl
  exact ⟨hm,hI,hE.trans (last_radius he hr).1⟩

def inputAt (p q : TermData) (R : ℝ) (P : ℕ → Program U X Y) (o : Reply U)
    (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) (u : Ω → X × Y) (s j : ℕ) (ω : Ω) : Input X Y :=
  let r := rad R s
  let n := nScale p q r
  let t := trajectory p q r (P s) o (a s) (b s) (sequence p q R P o a b u s) j
  (t ω, response (a s) j (batch p.V n r) (xQuery j ∘ t) ω,
    response (b s) j (batch q.V n r) (yQuery j ∘ t) ω)

def exactCalls (p q : TermData) (R : ℝ) (S : ℕ) (P : ℕ → Program U X Y) (o : Reply U)
    (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) (u : Ω → X × Y) (ω : Ω) (i : Oracle.Id) : ℕ :=
  ∑ s ∈ range S, ∑ j ∈ range (steps (nScale p q (rad R s))),
    (P s j (inputAt p q R P o a b u s j ω)).count o i

omit [CompleteSpace X] [CompleteSpace Y] mΩ in
theorem path_cost (hP : ∀ s, Solver G (nScale p q (rad R s)) (P s))
    (w : W) (S : ℕ) (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) (u : Ω → X × Y)
    (ω : Ω) (i : Oracle.Id) :
    (exactCalls p q R S P (O w) a b u ω i : ℝ) ≤ couplingCost p q M N c R S * D i := by
  unfold exactCalls couplingCost
  rw [Nat.cast_sum, sum_mul]
  refine sum_le_sum fun s _ ↦ ?_
  rw [Nat.cast_sum, mul_assoc]
  refine (sum_le_sum (fun j hj ↦ (hP s).calls j (mem_range.mp hj) _ w i)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]


/-- The two stochastic sample counts, deterministic program and actual
coupling count belong to the same execution. This is the normalized statement
after choosing the smaller diagonal block first. -/
theorem two_level {G : Link O X Y M N c (price 2)}
    (hG : Linked G) (hm : M ≤ N) (p q : TermData) (he : 0 < ε) (hr : ε < R) :
    let S := stages R ε
    let T := work p q R S
    ∃ P : ℕ → Program U X Y, (∀ s, Solver G (nScale p q (rad R s)) (P s)) ∧
      T ≤ S + 200 * (order p R S + order q R S) ∧
      (samples p q p.V R S : ℝ) ≤ 33*T + 1600*p.V/ε ∧
      (samples p q q.V R S : ℝ) ≤ 33*T + 1600*q.V/ε ∧
      ∀ (w : W) (f : Remainder X p) (g : Remainder Y q) (z : Pair X Y)
        (H : ℕ → ℕ → MeasurableSpace Ω) (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) (u : Ω → X × Y),
        Solution G w f.val g.val z → (∀ i, Continuous (O w i)) →
        Samples μ H f g R S a b → Ok μ (H 0 0) z R u →
        Ok μ (H S 0) z ε (sequence p q R P (O w) a b u S) ∧
        ∀ ω i, (exactCalls p q R S P (O w) a b u ω i : ℝ) ≤
          constant * (T * √(1+M) + S * target M N c) * price 2 i := by
  intro S T
  choose P hP using (fun s : ℕ ↦ solver hG hm (nScale_one p q (rad R s)))
  refine ⟨P,hP,scale_sum p q (he.trans hr) S,sample_cost p q he hr p.var,
    sample_cost p q he hr q.var,?_⟩
  intro w f g z H a b u hz ho hs hi
  refine ⟨accuracy hz ho he hr hP hs hi,fun ω i ↦ ?_⟩
  exact (path_cost hP w S a b u ω i).trans (mul_le_mul_of_nonneg_right
    (coupling_sum p q (G.left 0).pos G.pos R S)
    (by unfold price; split <;> norm_num))

end Saddle.Stochastic
