import Saddle.TraceSeparateLower
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
open scoped ENNReal
variable {d : ℕ} {S T Ω : Type} [TopologicalSpace S] [TopologicalSpace T] [MeasurableSpace Ω]
variable {A : Params} {B : Shape} {σ : Measure Ω} [IsProbabilityMeasure σ]
local instance TraceExecMs (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance TraceExecBs (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi
def readTape {n : ℕ} (a : Fin n → Letter d) (i : ℕ) : Pt d :=
  if hi : i < n then (a ⟨i,hi⟩).2.2.2 else 0

def decideTree (q : Tree (V d)) : Decision d := (halted q,which q,nextQuery q,result q)

variable {p : Tree (V d)} (h : Regular (fun _ : Unit ↦ p))

def compile (Ω : Type) [MeasurableSpace Ω] {p : Tree (V d)}
    (hp : Regular (fun _ : Unit ↦ p)) : Method Ω d where
  act t z := decideTree (after p t (readTape z.2))
  meas t := by
    have hm : Measurable (fun z : Ω × (Fin t → Letter d) ↦ readTape z.2) := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i < t
      · simp only [readTape, dif_pos hi]
        exact ((measurable_pi_apply (⟨i,hi⟩ : Fin t)).comp measurable_snd).snd.snd.snd
      · simp only [readTape, dif_neg hi]
        exact measurable_const
    obtain ⟨hq,hr,j,b,hb⟩ := Tape.whole hp t
    simp only [decideTree,fun v ↦ (hb v).1,fun v ↦ (hb v).2]
    exact measurable_const.prodMk (measurable_const.prodMk
      ((hq.measurable.comp hm).prodMk (hr.measurable.comp hm)))

def now (p : Tree (V d)) (x : Memory Ω d) :=
  after p x.2.1 (fun i ↦ (x.2.2 i).2.2.2)

theorem decide_now (x : Memory Ω d) :
    dec (compile Ω h) x = decideTree (now p x) := by
  apply congrArg decideTree
  apply after_congr
  intro i hi
  simp only [readTape, dif_pos hi]

theorem now_push (x : Memory Ω d) (a : ℝ × Pt d) :
    now p (push (compile Ω h) x a) = step a.2 (now p x) := by
  let y := push (compile Ω h) x a
  have he : after p x.2.1 (fun i ↦ (y.2.2 i).2.2.2) = now p x := by
    apply after_congr
    intro i hi
    simp only [y,push,if_neg hi.ne]
  change step (y.2.2 x.2.1).2.2.2 (after p x.2.1 (fun i ↦ (y.2.2 i).2.2.2)) = _
  rw [he]
  simp only [y,push,if_true]

theorem execute_from (o : Feed d) (j : Oracle.Id) (q : Tree (V d))
    (x : Memory Ω d) (he : now p x = q) :
    let O := fun i z ↦ (o i z).2
    Finishes (compile Ω h) j o x (q.count O j) (q.run O) := by
  dsimp only
  induction q generalizing x with
  | done z =>
    have hd := (decide_now h x).trans (congrArg decideTree he)
    have hh : halt (compile Ω h) x = true := congrArg Prod.fst hd
    have hz : out (compile Ω h) x = z := congrArg (fun r : Decision d ↦ r.2.2.2) hd
    rw [Plan.run,Plan.count,← hz]
    exact .stop hh
  | ask i z k ih =>
    have hd := (decide_now h x).trans (congrArg decideTree he)
    have hh : halt (compile Ω h) x = false := congrArg Prod.fst hd
    have hl : label (compile Ω h) x = i := congrArg (fun r : Decision d ↦ r.2.1) hd
    have hq : query (compile Ω h) x = z := congrArg (fun r : Decision d ↦ r.2.2.1) hd
    have hn : now p (next (compile Ω h) o x) = k (o i z).2 := by
      rw [next,now_push,he,hl,hq]; rfl
    have hn' := Finishes.ask (j := j) hh (ih (o i z).2 _ hn)
    simp only [hl, eq_comm (a := i) (b := j)] at hn'
    exact hn'

theorem execute (w : Instance (V d) (V d) A) (ω : Ω) (j : Oracle.Id) :
    let O := Instance.oracle A w
    Finishes (compile Ω h) j (info w) (start ω) (p.count O j) (p.run O) := by
  have he : (fun i z ↦ (info w i z).2) = Instance.oracle A w := by
    funext i z
    fin_cases i <;> rfl
  have hx := execute_from h (info w) j p (start ω) rfl
  dsimp only at hx
  rw [he] at hx
  exact hx

end Multi

end Saddle.Hard.Sample

