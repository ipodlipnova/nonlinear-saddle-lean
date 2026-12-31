import Saddle.Readout

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}
open Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
local instance (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩
variable {D T : ℕ} {p : Rules D}
variable {L R : Pt D → Bundle m n} {o : GroupR m n → Access D}

def localStep (o : GroupR m n → Access D) (e : V n) (L R : Pt D → Bundle m n) :=
  ∀ {d t : ℕ} (v : GroupR m n → Fin d → V n) (z : GroupR m n → Pt D),
    Known (recAt t e v) z →
    (∀ i, fixedAt (recAt t e v) i (fun x ↦ L (z x) i)) →
    (∀ i, fixedAt (recAt t e v) i (fun x ↦ R (z x) i)) →
    Known (recAt (t+1) e v) (fun x ↦ o x (z x))

theorem rounds (he : ‖e‖ = 1) (hk : 0 < k)
    (hp : JointRules (fun _ : Unit ↦ p))
    (ho : Measurable (fun z : GroupR m n × Pt D ↦ o z.1 z.2))
    (hl : Measurable L) (hr : Measurable R) (step : localStep o e L R)
    (t : ℕ) (hn : t*(2*m)+k ≤ n) :
    ∃ v : GroupR m n → Fin (t*(2*m)) → V n, State m n k (t*(2*m)) t e v ∧
      Known (recAt t e v) (fun x ↦ p.logbook (o x) t) := by
  induction t with
  | zero =>
    rw [zero_mul]
    exact ⟨_,init m k he,fun _ _ _ ↦ rfl⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hn ⊢
    obtain ⟨v,S,hv⟩ := ih (by omega)
    let z := fun x ↦ p.ask (p.logbook (o x) t)
    have hz : Measurable z := (hp _ (fun _ ↦ ()) _ measurable_const (logged hp ho t)).1
    have hu : Known (recAt t e v) z := fun x g h ↦ congrArg p.ask (hv x g h)
    obtain ⟨w,W,hw,hL,hR⟩ := S.two hk hn (L ∘ z) (R ∘ z) (hl.comp hz) (hr.comp hz)
      (fun x g h ↦ congrArg L (hu x g h)) (fun x g h ↦ congrArg R (hu x g h))
    refine ⟨w,W.advance,?_⟩
    have hq := step w z (fun x g h ↦ hu x g (hw _ _ h)) hL hR
    intro x g h
    have h' := hw x g (advance_le x g h)
    exact congrArg₂ List.cons (Prod.ext (hu x g h') (hq x g h)) (hv x g h')

theorem read_state (he : ‖e‖ = 1) (hk : 0 < k)
    (hp : JointRules (fun _ : Unit ↦ p))
    (ho : Measurable (fun z : GroupR m n × Pt D ↦ o z.1 z.2))
    (hl : Measurable L) (hr : Measurable R) (step : localStep o e L R)
    (hn : (T+1)*(2*m)+k ≤ n) :
    ∃ v : GroupR m n → Fin ((T+1)*(2*m)) → V n, State m n k ((T+1)*(2*m)) T e v ∧
      let z := fun x ↦ p.predict T (p.logbook (o x) T)
      (∀ i, fixedAt (recAt T e v) i (fun x ↦ L (z x) i)) ∧
      (∀ i, fixedAt (recAt T e v) i (fun x ↦ R (z x) i)) := by
  rw [Nat.succ_mul] at hn ⊢
  obtain ⟨v,S,hv⟩ := rounds he hk hp ho hl hr step T (by omega)
  let z := fun x ↦ p.predict T (p.logbook (o x) T)
  have hz : Measurable z := predict_meas hp ho T
  have hu : Known (recAt T e v) z := fun x g h ↦ congrArg (p.predict T) (hv x g h)
  obtain ⟨w,W,_,hL,hR⟩ := S.two hk hn (L ∘ z) (R ∘ z) (hl.comp hz) (hr.comp hz)
    (fun x g h ↦ congrArg L (hu x g h)) (fun x g h ↦ congrArg R (hu x g h))
  exact ⟨w,W,hL,hR⟩

def trail (x : GroupR (m+1) n) (a : Bundle (m+1) n) : ℕ → V n :=
  fun i ↦ if hi : i < m+1 then (x ⟨i,hi⟩)⁻¹ (a ⟨i,hi⟩) else 0

theorem read_visible {v : GroupR (m+1) n → Fin d → V n}
    {a : GroupR (m+1) n → Bundle (m+1) n}
    (h : ∀ i, fixedAt (recAt T e v) i (fun x ↦ a x i)) (x : GroupR (m+1) n) :
    visible (v x) (trail x (a x)) m T := by
  intro i hi
  obtain ⟨hi,hl⟩ := Finset.mem_Ico.mp hi
  rw [trail,dif_pos hl]
  exact ((h ⟨i,hl⟩).canonical x).span (by change T ≤ i;omega)
end Saddle.Hard.Rotation

