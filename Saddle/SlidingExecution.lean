import Saddle.SlidingDispatch
import Saddle.SlideAdapted

/-! # An adapted execution of the restart schedule using two separate sample streams -/
noncomputable section
namespace Saddle.Stochastic.Sliding
open Saddle.Oracle Saddle.Holder MeasureTheory

variable {W U X Y Ω : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {O : System W U} {M N c R ε : ℝ} {D : Bill}
variable {p q : TermData} {G : Link O X Y M N c D} {w : W}
  {f : Remainder X p} {g : Remainder Y q} {z : Energy.Pair X Y}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {F : ℕ → MeasurableSpace Ω} {a : Stream Ω X} {b : Stream Ω Y}

theorem laws_ofFn {k : ℕ} (p : Fin k → Pair X) {j : ℕ} {a : Source Ω X}
    (h : ∀ i, Law μ F a (j + i.val) (p i)) : Laws μ F a (List.ofFn p) j := by
  induction k generalizing j with
  | zero => simp [Laws]
  | succ k ih =>
    rw [List.ofFn_succ, Laws]
    refine ⟨by simpa using h 0, ih _ ?_⟩
    intro i
    rw [Nat.add_right_comm, Nat.add_assoc]
    exact h i.succ

def routed (L : Layout G w f g) (a : Stream Ω X) (b : Stream Ω Y)
    (r : ℝ) : Source Ω (Energy.Pair X Y) :=
  fun j ↦ if hj : j < L.n then
    route L (fun n ω z ↦ firstMap X Y (a n ω z.fst)) (fun n ω z ↦ secondMap X Y (b n ω z.snd))
      (rank (pars L.parts) (opLip L.parts) r (r / 4) ⟨j, hj⟩)
  else 0

theorem levels_nonempty (L : Layout G w f g) (hr : 0 < R) : levelsAt L hr ≠ [] := by
  intro h
  have he := congrArg List.length h
  simp only [levelsAt, arranged, List.length_ofFn, List.length_nil] at he
  exact (Nat.not_lt_zero L.g.val) (he ▸ L.g.isLt)

variable [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure μ]

theorem routed_laws (L : Layout G w f g) (hr : 0 < R) (hF : Monotone F)
    (ha : Observed μ F a f.grad p.V) (hb : Observed μ F b g.grad q.V) :
    Laws μ F (routed L a b R) (levelsAt L hr) 0 := by
  apply laws_ofFn
  intro i
  rw [zero_add]
  constructor
  have hh := route_observed L hF (observe_first (Y := Y) (f := f) ha)
    (observe_second (X := X) (g := g) hb) rfl rfl
    (rank (pars L.parts) (opLip L.parts) R (R / 4) i)
  unfold routed
  rw [dif_pos i.isLt]
  exact hh

/-- Absolute index of the first observation slot at a restart. -/
def startTime (L : Layout G w f g) (hr : 0 < R) : ℕ → ℕ
  | 0 => 0
  | s + 1 => startTime L hr s + work (levelsAt L (rad_pos hr s))

def restarted (L : Layout G w f g) (hr : 0 < R) (a : Stream Ω X) (b : Stream Ω Y)
    (u : Energy.Pair X Y) : ℕ → Ω → Energy.Pair X Y
  | 0 => fun _ ↦ u
  | s + 1 => slide (routed L a b (rad R s)) (levelsAt L (rad_pos hr s))
      (startTime L hr s) (restarted L hr a b u s)

theorem restart_run (L : Layout G w f g) (hr : 0 < R) (u : Energy.Pair X Y)
    (hF : Monotone F) (hF' : ∀ t, F t ≤ mΩ)
    (ha : Observed μ F a f.grad p.V) (hb : Observed μ F b g.grad q.V) (S : ℕ) :
    Restarts μ L hr S (restarted L hr a b u) ∧
    AEStronglyMeasurable[F (startTime L hr S)] (restarted L hr a b u S) μ := by
  induction S with
  | zero =>
    exact ⟨fun s hs ↦ (Nat.not_lt_zero s hs).elim, aestronglyMeasurable_const⟩
  | succ S ih =>
    obtain ⟨h, hm⟩ := slide_run hF hF' (levels_nonempty L (rad_pos hr S))
      (routed_laws L (rad_pos hr S) hF ha hb) ih.2
    refine ⟨?_, hm⟩
    intro s hs
    rcases Nat.lt_succ_iff.mp hs |>.eq_or_lt with rfl | hs
    · exact h
    · exact ih.1 s hs

set_option maxHeartbeats 1500000 in
/-- Proposition 5.2 from the two individual oracle contracts. The output is the
computed recursive solution. No execution, radius propagation or gap bound is assumed. -/
theorem proposition52 (G : Link O X Y M N c D) (w : W)
    (f : Remainder X p) (g : Remainder Y q) (he : 0 < ε) (hr : ε < R)
    (hz : Solution G w f.val g.val z) (u : Energy.Pair X Y) (hi : ‖u - z‖ ^ 2 ≤ R)
    (hF : Monotone F) (hF' : ∀ t, F t ≤ mΩ)
    (ha : Observed μ F a f.grad p.V) (hb : Observed μ F b g.grad q.V) :
    let S := stages R ε
    let L := blocks G w f g
    let y := restarted L (he.trans hr) a b u S
    AEStronglyMeasurable[F (startTime L (he.trans hr) S)] y μ ∧
    (∫ ω, ‖y ω - z‖ ^ 2 ∂μ) ≤ ε ∧
    (fCost L R ε : ℝ) ≤ 64 * factor * (S + order p R S + p.V / ε) ∧
    (gCost L R ε : ℝ) ≤ 64 * factor * (S + order q R S + q.V / ε) ∧
    (jointCost L R ε : ℝ) ≤ 128 * factor * ((1 + max M N + c) * S) := by
  intro S L y
  obtain ⟨h, hm⟩ := restart_run L (he.trans hr) u hF hF' ha hb S
  exact ⟨hm, sliding52 G w f g he hr hz u hi _ rfl h⟩

end Saddle.Stochastic.Sliding
