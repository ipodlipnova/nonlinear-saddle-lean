import Saddle.AdaptiveSymmetry

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}

theorem advance_le (x g : GroupR m n) (h : recAt (t+1) e v x g) : recAt t e v x g := by
  intro i
  refine ⟨(h i).1,?_⟩
  have hh := (h i).2
  by_cases hi : i.val < t
  · simpa only [extra,part,if_pos hi,if_pos (Nat.lt_succ_of_lt hi)] using hh
  · simp [extra,part,hi]

theorem State.advance (S : State m n k d t e v) : State m n k d (t+1) e v := by
  let a := fun x : GroupR m n ↦ fun i ↦ extra (t+1) e i x
  have ha : Measurable a := measurable_pi_lambda _ fun i ↦ extra_meas _ _ i
  have he : equivariant (recAt t e v) a := fun _ _ _ ↦ rfl
  have h : recAt (t+1) e v = add (recAt t e v) a := by
    funext x g;apply propext
    exact ⟨fun h ↦ ⟨advance_le x g h,funext fun i ↦ (h i).2⟩,
      fun h i ↦ ⟨(h.1 i).1,congrFun h.2 i⟩⟩
  refine ⟨?_,fun x g h ↦ S.known _ _ (advance_le x g h),S.meas,S.copies⟩
  rw [h];exact S.ready.attach ha (Or.inr he)

def fixedAt (s : GroupR m n → GroupR m n → Prop) (i : Fin m) (u : GroupR m n → V n) :=
  ∀ x g, s x g → g i (u x) = u x

theorem State.many (S : State m n k d t e v) (hk : 0 < k)
    {r : ℕ} (hd : d+r+k ≤ n) (I : Fin r → Fin m) (z : Fin r → GroupR m n → V n)
    (hm : ∀ i, Measurable (z i)) (hu : ∀ i, Known (recAt t e v) (z i)) :
    ∃ v' : GroupR m n → Fin (d+r) → V n, State m n k (d+r) t e v' ∧
      (∀ x g, recAt t e v' x g → recAt t e v x g) ∧
      ∀ i, fixedAt (recAt t e v') (I i) (z i) := by
  induction r with
  | zero => exact ⟨v,S,fun _ _ h ↦ h,fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨w,hw,hb,hf⟩ := ih (by omega) (fun j ↦ I j.succ) (fun j ↦ z j.succ)
      (fun j ↦ hm j.succ) (fun j ↦ hu j.succ)
    obtain ⟨v',h',hl,hg⟩ := hw.probe (by omega) hk (I 0) (hm 0) (fun x g h ↦ hu 0 x g (hb x g h))
    refine ⟨v',h',fun x g h ↦ hb _ _ (hl _ _ h),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hg
    | succ i => exact fun x g h ↦ hf i x g (hl _ _ h)

theorem State.two (S : State m n k d t e v) (hk : 0 < k)
    (hd : d+2*m+k ≤ n) (z y : GroupR m n → Bundle m n)
    (hz : Measurable z) (hy : Measurable y) (hu : Known (recAt t e v) z)
    (hr : Known (recAt t e v) y) :
    ∃ v' : GroupR m n → Fin (d+2*m) → V n, State m n k (d+2*m) t e v' ∧
      (∀ x g, recAt t e v' x g → recAt t e v x g) ∧
      (∀ i, fixedAt (recAt t e v') i (fun x ↦ z x i)) ∧
      (∀ i, fixedAt (recAt t e v') i (fun x ↦ y x i)) := by
  obtain ⟨v₁,h₁,hb,hu₁⟩ := S.many (r:=m) hk (by omega) id (fun i x ↦ z x i)
    (fun i ↦ (measurable_pi_apply i).comp hz)
    (fun i x g h ↦ congrFun (hu x g h) i)
  obtain ⟨v₂,h₂,hc,hu₂⟩ := h₁.many (r:=m) hk (by omega) id (fun i x ↦ y x i)
    (fun i ↦ (measurable_pi_apply i).comp hy)
    (fun i x g h ↦ congrFun (hr x g (hb x g h)) i)
  rw [two_mul,← add_assoc]
  exact ⟨v₂,h₂,fun x g h ↦ hb _ _ (hc _ _ h),fun i x g h ↦ hu₁ i x g (hc _ _ h),hu₂⟩
end Saddle.Hard.Rotation
