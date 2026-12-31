import Saddle.TraceProduct
noncomputable section
namespace Saddle.Oracle.Trace.Finite
open Real MeasureTheory Saddle.Budgets Saddle.Hard.Sample.Tape
variable {U S : Type} [Zero U]

/-- Chronological log on a true run. The optional scalar is ignored by the algorithm. -/
def log (o : Reply U) (val : Oracle.Id → U → ℝ) : Plan U U → ℕ → Entry U
  | .done z, _ => (0,z,0,z)
  | .ask i z _, 0 => (i,z,val i z,o i z)
  | .ask i z k, n+1 => log o val (k (o i z)) n

omit [Zero U] in
theorem end_read {q : Plan U U} {l : List Oracle.Id} (hl : Fixed q l)
    (o : Reply U) (val : Oracle.Id → U → ℝ) :
    read l.length q (fun i ↦ (log o val q i.val).2.2.2) = .done (q.run o) := by
  induction hl with
  | done => rfl
  | @ask i z k l _ ih =>
    simp only [List.length_cons,read,Fin.val_zero,log,advance,Fin.val_succ,Plan.run]
    exact ih (o i z)

theorem each_read {q : Plan U U} {l : List Oracle.Id} (hl : Fixed q l)
    (o : Reply U) (val : Oracle.Id → U → ℝ) (n : ℕ) (hn : n < l.length) :
    let r := log o val q n
    action (read n q (fun i ↦ (log o val q i.val).2.2.2)) = (false,r.1,r.2.1,0) ∧
      r.2.2 = (val r.1 r.2.1,o r.1 r.2.1) := by
  induction hl generalizing n with
  | done => simp at hn
  | @ask i z k l _ ih =>
    cases n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n =>
      simp only [read,Fin.val_zero,log,advance,Fin.val_succ]
      exact ih (o i z) n (Nat.lt_of_succ_lt_succ hn)

/-- One schedule witnesses totality on all histories, the genuine run and every cost. -/
def Implements [TopologicalSpace U] (q : Plan U U) :=
  Jointly q ∧ ∃ l : List Oracle.Id, Fixed q l ∧
    (∀ n (v : Fin n → U), (action (read n q v)).1 = true ↔ l.length ≤ n) ∧
    ∀ (o : Reply U) (val : Oracle.Id → U → ℝ),
      (∀ i, q.count o i = l.count i) ∧
      (∀ n < l.length, let r := log o val q n
        action (read n q (fun i ↦ (log o val q i.val).2.2.2)) = (false,r.1,r.2.1,0) ∧
          r.2.2 = (val r.1 r.2.1,o r.1 r.2.1)) ∧
      read l.length q (fun i ↦ (log o val q i.val).2.2.2) = .done (q.run o)

theorem implements [TopologicalSpace U] [SecondCountableTopology U] {q : Plan U U}
    (h : Regular (fun _ : Unit ↦ q)) : Implements q := by
  obtain ⟨l,hl⟩ := schedule h
  have hf := hl ()
  exact ⟨measurable_policy h,l,hf,stopped hf,fun o val ↦
    ⟨hf.count o,each_read hf o val,end_read hf o val⟩⟩

end Saddle.Oracle.Trace.Finite
