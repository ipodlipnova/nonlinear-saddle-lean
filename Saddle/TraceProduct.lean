import Saddle.TraceSchedule
noncomputable section
namespace Saddle.Oracle.Trace.Finite
open Real MeasureTheory Saddle.Budgets Saddle.Hard.Sample.Tape
variable {U S : Type} [Zero U]

abbrev Entry (U : Type) := Oracle.Id × U × ℝ × U

def advance : Plan U U → U → Plan U U
  | .done z, _ => .done z
  | .ask _ _ k, v => k v

def action : Plan U U → Bool × Oracle.Id × U × U
  | .done z => (true,0,0,z)
  | .ask i z _ => (false,i,z,0)

/-- Read the vector answers, oldest first. All histories are allowed. -/
def read : ∀ n : ℕ, Plan U U → (Fin n → U) → Plan U U
  | 0, q, _ => q
  | n+1, q, v => read n (advance q (v 0)) (fun i ↦ v i.succ)

def rule (q : Plan U U) (n : ℕ) {Ω : Type} (z : Ω × (Fin n → Entry U)) :=
  action (read n q (fun i ↦ (z.2 i).2.2.2))

/-- The measured decision includes the stop bit, oracle label, query and output. -/
def Jointly [TopologicalSpace U] (q : Plan U U) :=
  let _ : MeasurableSpace U := borel U
  ∀ (Ω : Type) [MeasurableSpace Ω] (n : ℕ), Measurable (rule q n (Ω := Ω))

theorem stopped {q : Plan U U} {l : List Oracle.Id} (hl : Fixed q l)
    (n : ℕ) (v : Fin n → U) :
    (action (read n q v)).1 = true ↔ l.length ≤ n := by
  induction n generalizing l q with
  | zero => cases hl <;> simp [read,action]
  | succ n ih =>
    cases hl with
    | @done z =>
      simpa only [read,advance,List.length_nil,Nat.zero_le] using
        (ih (q := .done z) .done (fun i ↦ v i.succ))
    | ask h =>
      simpa only [read,advance,List.length_cons,Nat.succ_le_succ_iff] using
        (ih (h (v 0)) (fun i ↦ v i.succ))

variable [TopologicalSpace U] [TopologicalSpace S]

omit [Zero U] in
theorem advance_reg {p : S → Plan U U} (hp : Regular p) {v : S → U} (hv : Continuous v) :
    Regular (fun s ↦ advance (p s) (v s)) := by
  cases hp with
  | done f hf => exact .done _ hf
  | ask i x k hx hk => exact hk.pre (continuous_id.prodMk hv)

omit [Zero U] in
theorem read_reg {p : S → Plan U U} (hp : Regular p)
    (n : ℕ) {v : S → Fin n → U} (hv : Continuous v) :
    Regular (fun s ↦ read n (p s) (v s)) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    exact ih (advance_reg hp ((continuous_apply 0).comp hv))
      (v := fun s i ↦ v s i.succ) (continuous_pi fun i ↦ (continuous_apply i.succ).comp hv)

theorem actions {p : S → Plan U U} (hp : Regular p) :
    Continuous (fun s ↦ action (p s)) := by
  cases hp with
  | done f hf =>
    exact continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk hf))
  | ask i x k hx hk =>
    exact continuous_const.prodMk (continuous_const.prodMk (hx.prodMk continuous_const))

theorem measurable_policy [SecondCountableTopology U] {q : Plan U U}
    (h : Regular (fun _ : Unit ↦ q)) : Jointly q := by
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  intro Ω _ n
  have hc : Continuous (fun v : Fin n → U ↦ action (read n q v)) :=
    actions (read_reg (h.pre (f := fun _ : Fin n → U ↦ ()) continuous_const) n continuous_id)
  have ht : Measurable (fun z : Ω × (Fin n → Entry U) ↦ fun i ↦ (z.2 i).2.2.2) :=
    measurable_pi_lambda _ fun i ↦ ((measurable_pi_apply i).comp measurable_snd).snd.snd.snd
  exact hc.measurable.comp ht

end Saddle.Oracle.Trace.Finite
