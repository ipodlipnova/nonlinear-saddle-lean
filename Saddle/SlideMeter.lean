import Saddle.SlideBill
import Saddle.SlidingExecution

/-!
# Connecting the evaluated tree to the three restart bills

A sorted stage is read at the inverse permutation of a component's original
position. An absorbed affine component costs just its cached query. The two
zero operators and the known quadratic gradient cost no oracle evaluations.
-/

noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Holder MeasureTheory Finset

variable {W U X Y Ω : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System W U} {M N c R ε : ℝ} {D : Bill}
variable {p q : TermData} {G : Link O X Y M N c D} {w : W}
  {f : Remainder X p} {g : Remainder Y q} {z : Energy.Pair X Y}

/-- Evaluate one actual round of the restart procedure and read the counters
for the original label i. Reading another counter does not change the answer. -/
def meter (L : Layout G w f g) (hr : 0 < R) (a : Stream Ω X) (b : Stream Ω Y)
    (u : Energy.Pair X Y) (ω : Ω) (s : ℕ) (i : Fin L.n) :=
  let r := rad R s
  let ps := levelsAt L (rad_pos hr s)
  let j := (rank (pars L.parts) (opLip L.parts) r (r/4)).symm i
  let x := restarted L hr a b u s ω
  Tree.eval (routed L a b r) (operatorTable ps) ω j.val
    (build ps 0 (startTime L hr s) 1 1 0 0 0 (fun _ ↦ x))

theorem meter_correct (L : Layout G w f g) (hr : 0 < R) (a : Stream Ω X) (b : Stream Ω Y)
    (u : Energy.Pair X Y) (ω : Ω) (s : ℕ) (i : Fin L.n) :
    let m := meter L hr a b u ω s i
    let B := calls (pars L.parts) (opLip L.parts) (rad R s) i
    m.1.2 = restarted L hr a b u (s+1) ω ∧ m.2 = (B,2*B) := by
  let r := rad R s
  exact billed (tunedAt L.parts L.enabled (rad_pos hr s) (r/4))
    (schedule (pars L.parts) (opLip L.parts) r (r/4)) (fun _ ↦ rfl)
    ((rank (pars L.parts) (opLip L.parts) r (r/4)).symm i)
    (routed L a b r) (restarted L hr a b u s) (startTime L hr s) ω

def sampled (L : Layout G w f g) (hr : 0 < R) (a : Stream Ω X) (b : Stream Ω Y)
    (u : Energy.Pair X Y) (ω : Ω) (ε : ℝ) : Option (Fin L.n) → ℕ
  | none => 1
  | some i => ∑ s ∈ range (stages R ε), (meter L hr a b u ω s i).2.1

def coupled (L : Layout G w f g) (hr : 0 < R) (a : Stream Ω X) (b : Stream Ω Y)
    (u : Energy.Pair X Y) (ω : Ω) (ε : ℝ) :=
  ∑ s ∈ range (stages R ε), (meter L hr a b u ω s L.g).2.2

theorem sampled_correct (L : Layout G w f g) (hr : 0 < R) (a : Stream Ω X) (b : Stream Ω Y)
    (u : Energy.Pair X Y) (ω : Ω) (ε : ℝ) (i : Option (Fin L.n)) :
    sampled L hr a b u ω ε i = objectiveCalls L.parts R ε i := by
  cases i with
  | none => rfl
  | some i =>
    unfold sampled objectiveCalls total
    refine sum_congr rfl fun s _ ↦ ?_
    exact congrArg Prod.fst (meter_correct L hr a b u ω s i).2

theorem coupled_correct (L : Layout G w f g) (hr : 0 < R) (a : Stream Ω X) (b : Stream Ω Y)
    (u : Energy.Pair X Y) (ω : Ω) (ε : ℝ) :
    coupled L hr a b u ω ε = jointCost L R ε := by
  unfold coupled jointCost total
  rw [mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  exact congrArg Prod.snd (meter_correct L hr a b u ω s L.g).2

theorem table_ofFn {k : ℕ} (p : Fin k → Pair X) (i : Fin k) :
    operatorTable (List.ofFn p) i.val = (p i).Q := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ]
    exact Fin.cases rfl (fun j ↦ ih (fun l ↦ p l.succ) j) i

/-- Only the retained quadratic pair requires the nonlinear joint oracle. -/
theorem table_at (L : Layout G w f g) (hr : 0 < R) (i : Fin L.n) :
    let j := (rank (pars L.parts) (opLip L.parts) R (R/4)).symm i
    operatorTable (levelsAt L hr) j.val = if i = L.g then phi G w else 0 := by
  intro j
  rw [levelsAt,arranged,table_ofFn]
  change (L.parts (rank (pars L.parts) (opLip L.parts) R (R/4) j)).Q = _
  unfold j
  rw [Equiv.apply_symm_apply]
  by_cases hi : i = L.g
  · rw [if_pos hi,hi,L.gOp]
    rfl
  rw [if_neg hi]
  rcases L.cover i with h | h | h
  · have he := L.fst
    rw [← h] at he
    change L.parts i = left Y f at he
    rw [he]
    rfl
  · have he := L.snd
    rw [← h] at he
    change L.parts i = right X g at he
    rw [he]
    rfl
  · exact (hi h).elim

/-- Active objective labels and the exact joint label are disjoint. -/
theorem blocks_distinct (G : Link O X Y M N c D) (w : W)
    (f : Remainder X p) (g : Remainder Y q) :
    let L := blocks G w f g
    L.x ≠ some L.g ∧ L.y ≠ some L.g ∧ (∀ i, L.x = some i → L.y ≠ some i) := by
  unfold blocks pack
  split_ifs <;> dsimp only <;> decide

/-- The measured stage prices and the accuracy guarantee refer to exactly
the same execution. The costs hold pathwise, not just in expectation. -/
theorem metered52 [CompleteSpace X] [CompleteSpace Y]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℕ → MeasurableSpace Ω} {a : Stream Ω X} {b : Stream Ω Y}
    (G : Link O X Y M N c D) (w : W)
    (f : Remainder X p) (g : Remainder Y q) (he : 0 < ε) (hr : ε < R)
    (hz : Solution G w f.val g.val z) (u : Energy.Pair X Y) (hi : ‖u - z‖ ^ 2 ≤ R)
    (hF : Monotone F) (hF' : ∀ t, F t ≤ mΩ)
    (ha : Observed μ F a f.grad p.V) (hb : Observed μ F b g.grad q.V) :
    let S := stages R ε
    let L := blocks G w f g
    let y := restarted L (he.trans hr) a b u S
    AEStronglyMeasurable[F (startTime L (he.trans hr) S)] y μ ∧
    (∫ ω, ‖y ω - z‖ ^ 2 ∂μ) ≤ ε ∧
    ∀ ω, (sampled L (he.trans hr) a b u ω ε L.x : ℝ) ≤
        64 * factor * (S + order p R S + p.V / ε) ∧
      (sampled L (he.trans hr) a b u ω ε L.y : ℝ) ≤
        64 * factor * (S + order q R S + q.V / ε) ∧
      (coupled L (he.trans hr) a b u ω ε : ℝ) ≤
        128 * factor * ((1 + max M N + c) * S) := by
  intro S L y
  obtain ⟨hm,hz',hf,hg,hc⟩ := proposition52 G w f g he hr hz u hi hF hF' ha hb
  refine ⟨hm,hz',fun ω ↦ ?_⟩
  rw [sampled_correct,sampled_correct,coupled_correct]
  exact ⟨hf,hg,hc⟩

end Saddle.Stochastic.Sliding
