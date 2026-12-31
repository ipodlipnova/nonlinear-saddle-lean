import Saddle.TransportFix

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

variable {O : X → Access D}
theorem logged (hp : JointRules (fun _ : Unit ↦ p))
    (ho : Measurable (fun z : X × Pt D ↦ O z.1 z.2)) (t : ℕ) :
    Records (fun x ↦ p.logbook (O x) t) := by
  induction t with
  | zero => exact Records.empty
  | succ t ih =>
    have hq := (hp _ (fun _ ↦ ()) _ measurable_const ih).1
    exact Records.cons (hq.prodMk (ho.comp (measurable_id.prodMk hq))) ih

theorem predict_meas (hp : JointRules (fun _ : Unit ↦ p))
    (ho : Measurable (fun z : X × Pt D ↦ O z.1 z.2)) (t : ℕ) :
    Measurable (fun x ↦ p.predict t (p.logbook (O x) t)) := by
  classical
  let P := fun i x ↦ i ≤ t ∧ p.halt (p.logbook (O x) i) = true
  let Q := fun i x ↦ P i x ∨ i = t+1
  let f := fun (i : ℕ) x ↦ if i ≤ t then p.out (p.logbook (O x) i) else 0
  have hx (x : X) : ∃ i, Q i x := ⟨t+1,Or.inr rfl⟩
  have hm (i : ℕ) := (hp _ (fun _ ↦ ()) _ measurable_const (logged hp ho i)).2
  have hf (i : ℕ) : Measurable (f i) := by
    by_cases h : i ≤ t
    · simpa only [f,if_pos h] using (hm i).2
    · simp only [f,if_neg h];exact measurable_const
  have hQ (i : ℕ) : MeasurableSet {x | Q i x} := by
    simp only [Q,P,Set.ofPred_or,Set.ofPred_and]
    exact ((MeasurableSet.const _).inter (measurableSet_eq_fun (hm i).1 measurable_const)).union
      (MeasurableSet.const _)
  convert (Measurable.find (p:=Q) hf hQ hx) using 1
  funext x
  have iffP (i : ℕ) : (i ≤ t ∧ p.halt ((p.logbook (O x) t).drop (t-i)) = true) ↔ P i x :=
    and_congr_right fun hi ↦ by rw [p.earlier _ hi]
  unfold Rules.predict
  split
  next h =>
    obtain ⟨hl,hh⟩ := Nat.find_spec h
    have le := Nat.find_min' (hx x) (show Q (Nat.find h) x from Or.inl ((iffP _).mp ⟨hl,hh⟩))
    have h' : Nat.find (hx x) = Nat.find h := by
      refine le_antisymm le ?_
      rcases Nat.find_spec (hx x) with he|he
      · exact Nat.find_min' h ((iffP _).mpr he)
      · omega
    rw [h',p.earlier _ hl]
    simp [f,hl]
  next h =>
    have hl : ¬Nat.find (hx x) ≤ t := by
      intro hl
      rcases Nat.find_spec (hx x) with he|he
      · exact h ⟨_,(iffP _).mpr he⟩
      · omega
    simp [f,hl]
end Saddle.Hard.Rotation

