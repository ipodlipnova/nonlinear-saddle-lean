import Saddle.RemoveQuadratic

/-! Exact deterministic reductions for gradient-only adaptive programs.
The reduction discards the two free queries without looking at the full objective. -/
noncomputable section
namespace Saddle.Oracle

open Saddle.Energy

variable {X Y V : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace Plan

def free (B : Shape) (i : Id) (z : Pair X Y) :=
  if i = 0 then pair (B.μx • z.fst) (0:Y) else pair (0:X) (B.μy • z.snd)

def strip (B : Shape) (z t : Pair X Y) :=
  pair (t.fst - B.μx • z.fst) (t.snd - B.μy • z.snd)

def emulate (B : Shape) : Plan (Pair X Y) V → Plan (Pair X Y) V
  | .done v => .done v
  | .ask i z next =>
    if i = 2 then .ask 2 z (fun t ↦ emulate B (next (strip B z t)))
    else emulate B (next (free B i z))

def restore (B : Shape) : Plan (Pair X Y) V → Plan (Pair X Y) V
  | .done v => .done v
  | .ask _ z next =>
    .ask 2 z (fun t ↦ restore B (next (pair
      (t.fst + B.μx • z.fst) (t.snd + B.μy • z.snd))))

variable [CompleteSpace X] [CompleteSpace Y] {B : Shape}

theorem emulate_exact (w : Full X Y B) (p : Plan (Pair X Y) V) :
    (emulate B p).run (fun _ ↦ w.reply) = p.run (Instance.oracle B.params w.separate) ∧
    (emulate B p).total w.reply = p.count (Instance.oracle B.params w.separate) 2 := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask i z next ih =>
    by_cases h : i = 2
    · subst i
      rw [emulate, if_pos rfl, run, total, run, count, if_pos rfl]
      have hp := ih (strip B z (w.reply z))
      exact ⟨hp.1, congrArg (1 + ·) hp.2⟩
    · have he : Instance.oracle B.params w.separate i z = free B i z := by
        fin_cases i
        · rfl
        · rfl
        · exact (h rfl).elim
      rw [emulate, if_neg h, run, count, if_neg (Ne.symm h), zero_add, he]
      exact ih _

theorem restore_exact (w : Full X Y B) (p : Plan (Pair X Y) V) :
    (restore B p).run (Instance.oracle B.params w.separate) = p.run (fun _ ↦ w.reply) ∧
    (restore B p).count (Instance.oracle B.params w.separate) 2 = p.total w.reply := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask i z next ih =>
    have he : Instance.oracle B.params w.separate 2 z = strip B z (w.reply z) := rfl
    have hu : pair ((strip B z (w.reply z)).fst + B.μx • z.fst)
        ((strip B z (w.reply z)).snd + B.μy • z.snd) = w.reply z := by
      apply same_pair <;> simp [strip, pair]
    rw [restore, run, count, if_pos rfl, run, total, he, hu]
    exact ⟨(ih _).1, congrArg (1 + ·) (ih _).2⟩

end Plan

variable [CompleteSpace X] [CompleteSpace Y]

/-- Equality of achievable accuracy/budget pairs on the corresponding families.
No information bound or existence of a hard family is assumed. -/
theorem deterministic_equivalence (B : Shape) (u : Pair X Y) (ε : ℝ) (N : ℕ) :
    (∃ p : Plan (Pair X Y) (Pair X Y), ∀ w : Full X Y B,
      p.total w.reply ≤ N ∧ ∀ r, SaddleAt w.F r →
        distance B.params (p.run (fun _ ↦ w.reply)) r ≤ ε * distance B.params u r) ↔
    (∃ p : Plan (Pair X Y) (Pair X Y), ∀ w : Full X Y B,
      let o := Instance.oracle B.params w.separate
      p.count o 2 ≤ N ∧ ∀ r, SaddleAt w.separate.objective r →
        distance B.params (p.run o) r ≤ ε * distance B.params u r) := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p.restore B,fun w ↦ ?_⟩
    dsimp only
    rw [w.same_objective,(Plan.restore_exact w p).1,(Plan.restore_exact w p).2]
    exact hp w
  · rintro ⟨p,hp⟩
    refine ⟨p.emulate B,fun w ↦ ?_⟩
    rw [(Plan.emulate_exact w p).1,(Plan.emulate_exact w p).2,← w.same_objective]
    exact hp w

end Saddle.Oracle
