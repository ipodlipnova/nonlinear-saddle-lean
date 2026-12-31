import Saddle.Exchange

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}

theorem variants (S : State m n k d t e v) (hd : d+k+1 ≤ n) (i : Fin m) :
    ∃ b : Fin k → GroupR m n → V n, (∀ j, Measurable (b j)) ∧
      (∀ j, Known (recAt t e v) (b j)) ∧ (∀ j, orthFree t e v i (b j)) ∧
      ∀ x, Orthonormal ℝ (fun j ↦ b j x) := by
  obtain ⟨f,hf,ho⟩ := more n d k hd
  refine ⟨fun j x ↦ f (images v i x) (extra t e i x) j,?_,?_,?_,?_⟩
  · intro j
    exact (measurable_pi_apply j).comp
      (hf.comp ((S.img_meas i).prodMk (extra_meas t e i)))
  · intro j x g h;dsimp only;rw [S.img_known i _ _ h,extra_known t e i _ _ h]
  · intro j x
    obtain ⟨h1,h2⟩ := ho _ (extra t e i x) (S.img_ortho i x)
    exact ⟨h1.1 j,h2 j⟩
  · intro x;exact (ho _ _ (S.img_ortho i x)).1

theorem State.new_copies (S : State m n k d t e v)
    (hd : d+k+1 ≤ n) {a : GroupR m n → V n} (ha : orthFree t e v i a)
    (hm : Measurable a) (hk : Known (recAt t e v) a) :
    Copies (haar (GroupR m n)) k e (extend v i a) := by
  refine ⟨S.copies.unit,?_,?_,?_⟩
  · intro x;exact ortho_more (S.copies.frame x) (pull_orth ha x).1 (pull_orth ha x).2
  · intro j
    cases j using Fin.cases with
    | zero => exact (scalar (pull_meas i hm) (measurable_const (a:=e))).pow_const 2
    | succ j => exact S.copies.obs j
  · intro j
    cases j using Fin.cases with
    | succ j => exact S.copies.moves j
    | zero =>
      obtain ⟨b,hb,hb',ho,hort⟩ := variants S hd i
      refine ⟨fun l x ↦ swapAt i a (b l) x*x,fun l ↦
        swap_invariant S.ready ha (ho l) hm (hb l) hk (hb' l),?_⟩
      intro x
      change Orthonormal ℝ (fun l ↦ pull i a (swapAt i a (b l) x*x))
      apply orthonormal_iff_ite.mpr
      intro j l
      rw [exchange ha (ho j) hk,exchange ha (ho l) hk]
      unfold pull
      rw [((x i)⁻¹).inner_map_map]
      exact orthonormal_iff_ite.mp (hort x) j l

theorem State.probe (S : State m n k d t e v) (hd : d+k+1 ≤ n) (hk : 0 < k)
    (i : Fin m) (hm : Measurable u) (hu : Known (recAt t e v) u) :
    ∃ v' : GroupR m n → Fin (d+1) → V n, State m n k (d+1) t e v' ∧
      (∀ x g, recAt t e v' x g → recAt t e v x g) ∧
      ∀ x g, recAt t e v' x g → g i (u x) = u x := by
  have ha : orthFree t e v i (shift v i u t e) :=
    fun x ↦ dir_ok (by omega) (S.img_ortho i x) _ _
  have h1 := S.shift_meas i hm
  have h2 := S.shift_known i hu
  obtain ⟨hr,hv⟩ := S.gain i h1 h2
  refine ⟨extend v i (shift v i u t e),⟨hr,hv,meas_prepend (pull_meas i h1) S.meas,
    S.new_copies hd ha h1 h2⟩,?_,kept i⟩
  exact fun x g h j ↦ ⟨fun l ↦ (h j).1 l.succ,(h j).2⟩
end Saddle.Hard.Rotation
