import Saddle.PartialSplit
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi.Partial

variable (Q : Ω → Rules d) (hQ : FiniteHistory Q) (O : Access d) (u : Ω)

def state (n : ℕ) := (next (split Q hQ) (channel O))^[n] (start u)

theorem coordinates (n : ℕ) :
    (state Q hQ O u n).1 = u ∧ (state Q hQ O u n).2.1 = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [state,Function.iterate_succ_apply']
    exact ⟨ih.1,congrArg Nat.succ ih.2⟩

def seen (n k : ℕ) := book (state Q hQ O u n).2.2 k

theorem decision (n : ℕ) :
    dec (split Q hQ) (state Q hQ O u n) =
    let l := seen Q hQ O u n (n/2)
    if n%2 = 0 then ((Q u).halt l,(0 : Oracle.Id),(Q u).ask l,(Q u).out l)
    else (false,1,(Q u).ask l,(Q u).out l) := by
  rw [split_dec,(coordinates Q hQ O u n).1,(coordinates Q hQ O u n).2]
  rfl

theorem stay_before (n i : ℕ) (hi : i < n) :
    (state Q hQ O u (n+1)).2.2 i = (state Q hQ O u n).2.2 i := by
  rw [state,Function.iterate_succ_apply']
  change (next (split Q hQ) (channel O) (state Q hQ O u n)).2.2 i = _
  simp only [next,push,(coordinates Q hQ O u n).2,if_neg hi.ne]

theorem newest (n : ℕ) :
    (state Q hQ O u (n+1)).2.2 n =
      let a := dec (split Q hQ) (state Q hQ O u n)
      (a.2.1,a.2.2.1,channel O a.2.1 a.2.2.1) := by
  rw [state,Function.iterate_succ_apply']
  change (next (split Q hQ) (channel O) (state Q hQ O u n)).2.2 n = _
  simp only [next,push,(coordinates Q hQ O u n).2]
  rfl

theorem stable {k n : ℕ} (h : 2*k ≤ n) :
    seen Q hQ O u (n+1) k = seen Q hQ O u n k :=
  agree fun i hi ↦ stay_before Q hQ O u n i (hi.trans_le h)

theorem paired (k : ℕ) :
    seen Q hQ O u (2*k) k = (Q u).logbook O k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    have ht : seen Q hQ O u (2*k+1+1) k = (Q u).logbook O k :=
      (stable Q hQ O u (by omega)).trans ((stable Q hQ O u le_rfl).trans ih)
    have ho := (stable Q hQ O u le_rfl).trans ih
    unfold seen at ht ⊢
    rw [book,ht,stay_before Q hQ O u (2*k+1) (2*k) (by omega),newest,newest,
      decision,decision]
    simp only [show 2*k/2 = k by omega,show (2*k+1)/2 = k by omega,
      show 2*k%2 = 0 by omega,show (2*k+1)%2 = 1 by omega,one_ne_zero,if_false,ih,ho]
    rw [Rules.logbook]
    have hp (z : Pt d) : combine (0,z,channel O 0 z) (1,z,channel O 1 z) = (z,O z) := by
      simp only [combine,channel,project,Finite.part,one_ne_zero,if_false,pair]
      rfl
    exact congrArg (fun a ↦ a :: (Q u).logbook O k) (hp _)

end Multi.Partial
end Saddle.Hard.Sample
