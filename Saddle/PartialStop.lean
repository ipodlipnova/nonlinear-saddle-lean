import Saddle.PartialBook
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi.Partial

variable (Q : Ω → Rules d) (hQ : FiniteHistory Q) (O : Access d) (u : Ω)

theorem paired_even (k : ℕ) :
    dec (split Q hQ) (state Q hQ O u (2*k)) =
    let l := (Q u).logbook O k
    ((Q u).halt l, (0 : Oracle.Id), (Q u).ask l, (Q u).out l) := by
  rw [decision]
  simp only [show 2*k/2 = k by omega,show 2*k%2 = 0 by omega,paired,if_true]

theorem stop_split (t : ℕ) :
    stopsAt (split Q hQ) (channel O) (start u) t ↔
      ∃ k, t = 2*k ∧ (Q u).stops O k := by
  change (dec (split Q hQ) (state Q hQ O u t)).1 = true ↔ _
  constructor
  · intro ht
    have he : t%2 = 0 := by
      by_contra hn
      rw [decision] at ht
      simp only [if_neg hn, Bool.false_eq_true] at ht
    obtain ⟨k,hk⟩ : ∃ k, t = 2*k := ⟨t/2, by omega⟩
    rw [hk,paired_even] at ht
    exact ⟨k,hk,ht⟩
  · rintro ⟨k,rfl,hk⟩
    rw [paired_even]
    exact hk

theorem finite_split :
    (∃ t, stopsAt (split Q hQ) (channel O) (start u) t) ↔ ∃ k, (Q u).stops O k := by
  simp only [stop_split]
  constructor
  · rintro ⟨_,k,_,hk⟩;exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩;exact ⟨2*k,k,rfl,hk⟩

/-- Two partial calls at the same query simulate one full call. The equality
holds seed by seed, including immediate stopping and the nontermination convention. -/
theorem two_for_one :
    time (split Q hQ) (channel O) (start u) = 2 * (Q u).index O ∧
    answerAt (split Q hQ) (channel O) u = (Q u).out ((Q u).logbook O ((Q u).index O)) := by
  classical
  have he : time (split Q hQ) (channel O) (start u) = 2 * (Q u).index O := by
    unfold time
    by_cases h : ∃ k, (Q u).stops O k
    · have hq := Rules.index_first h
      have ht := (finite_split Q hQ O u).mpr h
      apply le_antisymm
      · exact Nat.find_min' _ (.inl ((stop_split Q hQ O u _).mpr ⟨_,rfl,hq.1⟩))
      · have hk := (Nat.find_spec (hasTime (split Q hQ) (channel O) (start u))).resolve_right
          (not_not.mpr ht)
        obtain ⟨k,hk',hs⟩ := (stop_split Q hQ O u _).mp hk
        rw [hk']
        apply Nat.mul_le_mul_left
        by_contra! hlt
        exact Bool.noConfusion (hs.symm.trans (hq.2 k hlt))
    · rw [Rules.index_zero h,mul_zero]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (m := 0)
        (.inr (mt (finite_split Q hQ O u).mp h)))
  refine ⟨he,?_⟩
  unfold answerAt
  rw [he]
  change (dec (split Q hQ) (state Q hQ O u (2 * (Q u).index O))).2.2.2 = _
  rw [paired_even]

end Multi.Partial
end Saddle.Hard.Sample
