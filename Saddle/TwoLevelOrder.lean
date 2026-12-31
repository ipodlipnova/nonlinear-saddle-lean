import Saddle.TwoLevel

/-! # Choosing the smaller diagonal block before seeing the instance -/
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

open Saddle.Noisy (Tape)

abbrev Method (U X Y : Type) := (ℕ → Program U X Y) ⊕ (ℕ → Program U Y X)

def output (p q : TermData) (R : ℝ) (P : Method U X Y) (o : Reply U)
    (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) (u : Ω → X × Y) (S : ℕ) :=
  match P with
  | .inl t => sequence p q R t o a b u S
  | .inr t => Prod.swap ∘ sequence q p R t o b a (Prod.swap ∘ u) S

def cost (p q : TermData) (R : ℝ) (S : ℕ) (P : Method U X Y) (o : Reply U)
    (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) (u : Ω → X × Y) (ω : Ω) (i : Oracle.Id) :=
  match P with
  | .inl t => exactCalls p q R S t o a b u ω i
  | .inr t => exactCalls q p R S t o b a (Prod.swap ∘ u) ω i

theorem nSwap (p q : TermData) (r : ℝ) : nScale q p r = nScale p q r := by
  unfold nScale; rw [max_comm (size q.v q.H r)]

omit [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure μ] in
theorem samples_swap {f : Remainder X p} {g : Remainder Y q} {S : ℕ}
    {H : ℕ → ℕ → MeasurableSpace Ω} {a : ℕ → Tape Ω X} {b : ℕ → Tape Ω Y}
    (hs : Samples μ H f g R S a b) : Samples μ H g f R S b a := by
  constructor
  · intro s h
    obtain ⟨hl, hp, hq⟩ := hs.draws s h
    constructor <;> rw [nSwap p q] <;> assumption
  · intro s h
    rw [nSwap p q]
    exact hs.history s h

omit [CompleteSpace X] [CompleteSpace Y] [IsProbabilityMeasure μ] [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
theorem ok_swap {u : Ω → X × Y} {z : Pair X Y} {m : MeasurableSpace Ω} (h : Ok (mΩ := mΩ) μ m z R u) :
    Ok (mΩ := mΩ) μ m (pair z.snd z.fst) R (Prod.swap ∘ u) := by
  have he : risk (pair z.snd z.fst) (Prod.swap ∘ u) = risk z u := by
    funext ω; exact add_comm _ _
  unfold Ok
  rw [he]
  exact ⟨h.1.snd.prodMk h.1.fst,h.2⟩

omit [CompleteSpace X] [CompleteSpace Y] [TopologicalSpace U] in
theorem solution_swap {f : Remainder X p} {g : Remainder Y q} {z : Pair X Y}
    (h : Solution G w f.val g.val z) :
    Solution G.swap w g.val f.val (pair z.snd z.fst) := by
  intro u
  rw [inner_neg_left]
  change g.val z.snd + f.val z.fst +
    -(⟪z.snd + G.dy w z.fst z.snd, u.fst-z.snd⟫ +
      ⟪z.fst + G.dx w z.fst z.snd, u.snd-z.fst⟫) ≤ g.val u.fst + f.val u.snd
  linarith only [h.statX u.snd,h.statY u.fst]

set_option maxHeartbeats 800000 in

/-- Both orders of the players. Labels 0 and 1 are never used by the exact solver. -/
theorem theorem54 {G : Link O X Y M N c (price 2)}
    (hG : Linked G) (p q : TermData) (he : 0 < ε) (hr : ε < R) :
    let S := stages R ε
    let T := work p q R S
    ∃ P : Method U X Y,
      T ≤ S + 200 * (order p R S + order q R S) ∧
      (samples p q p.V R S : ℝ) ≤ 33*T + 1600*p.V/ε ∧
      (samples p q q.V R S : ℝ) ≤ 33*T + 1600*q.V/ε ∧
      ∀ (w : W) (f : Remainder X p) (g : Remainder Y q) (z : Pair X Y)
        (H : ℕ → ℕ → MeasurableSpace Ω) (a : ℕ → Tape Ω X) (b : ℕ → Tape Ω Y) (u : Ω → X × Y),
        Solution G w f.val g.val z → (∀ i, Continuous (O w i)) →
        Samples μ H f g R S a b → Ok μ (H 0 0) z R u →
        Ok μ (H S 0) z ε (output p q R P (O w) a b u S) ∧
        ∀ ω i, (cost p q R S P (O w) a b u ω i : ℝ) ≤
          constant * (T * √(1+min M N) + S * target M N c) * price 2 i := by
  intro S T
  rcases le_total M N with hl|hl
  · obtain ⟨P,_,hs,hp,hq,h⟩ := two_level (μ := μ) hG hl p q he hr
    rw [min_eq_left hl]
    exact ⟨.inl P,hs,hp,hq,h⟩
  obtain ⟨P,_,_,_,_,h⟩ := two_level (μ := μ) hG.swap hl q p he hr
  refine ⟨.inr P,scale_sum p q (he.trans hr) S,sample_cost p q he hr p.var,
    sample_cost p q he hr q.var,?_⟩
  intro w f g z H a b u hz ho hs hi
  obtain ⟨herr,hc⟩ := h w g f _ H b a _ (solution_swap hz) ho (samples_swap hs) (ok_swap hi)
  have hw : work q p R S = T := by simp only [T, work, nSwap p q]
  have ht : target N M c = target M N c := by unfold target; rw [max_comm, mul_comm N]
  refine ⟨?_,?_⟩
  · have hh := ok_swap herr
    have hz2 : pair (pair z.snd z.fst).snd (pair z.snd z.fst).fst = z := rfl
    rw [hz2] at hh
    exact hh
  · rw [min_eq_right hl, ← hw, ← ht]
    exact hc

end Saddle.Stochastic
