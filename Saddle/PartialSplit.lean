import Saddle.PartialJoint
noncomputable section
namespace Saddle.Hard.Sample
open Real MeasureTheory Saddle.Hard.Axis Saddle.Resisting Saddle.Oracle Saddle.Simulation
open Saddle.Oracle.Trace
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
local instance (n : ℕ) : MeasurableSpace (Pt n) := borel (Pt n)
local instance (n : ℕ) : BorelSpace (Pt n) := ⟨rfl⟩

namespace Multi.Partial

abbrev Tape (d : ℕ) := ℕ → Letter d

/-- Pair consecutive partial entries into a single full entry.
Evaluation is total even if the two queries in a pair disagree. -/
def combine (a b : Letter d) : Entry d :=
  (a.2.1,a.2.2.1,pair a.2.2.2.fst b.2.2.2.snd)

def book (w : Tape d) : ℕ → History (V d)
  | 0 => []
  | k+1 => combine (w (2*k)) (w (2*k+1)) :: book w k

theorem recorded {Y : Type} [MeasurableSpace Y] {w : Y → Tape d} (hw : Measurable w)
    (k : ℕ) : Records (fun y ↦ book (w y) k) := by
  induction k with
  | zero => exact .empty
  | succ k ih =>
    have hm : Measurable (fun z : Letter d × Letter d ↦ combine z.1 z.2) := by
      refine measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.fst.prodMk ?_)
      have hc : Continuous (fun z : Pt d × Pt d ↦ pair z.1.fst z.2.snd) := by
        unfold pair
        fun_prop
      exact hc.measurable.comp
        (measurable_fst.snd.snd.snd.prodMk measurable_snd.snd.snd.snd)
    exact .cons (hm.comp (((measurable_pi_apply (2*k)).comp hw).prodMk
      ((measurable_pi_apply (2*k+1)).comp hw))) ih

theorem agree {w v : Tape d} {k : ℕ} (h : ∀ i < 2*k, w i = v i) :
    book w k = book v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [book,book,h (2*k) (by omega),h (2*k+1) (by omega),ih (fun i hi ↦ h i (by omega))]

def pad (t : ℕ) (g : Fin t → Letter d) : Tape d :=
  fun i ↦ if h : i < t then g ⟨i,h⟩ else (0,0,0,0)

variable (Q : Ω → Rules d)

def halfStep (t : ℕ) (u : Ω) (w : Tape d) : Decision d :=
  let l := book w (t/2)
  if t % 2 = 0 then ((Q u).halt l,0,(Q u).ask l,(Q u).out l)
  else (false,1,(Q u).ask l,(Q u).out l)

def split (hQ : FiniteHistory Q) : Method Ω d where
  act t z := halfStep Q t z.1 (pad t z.2)
  meas t := by
    have hm : Measurable (fun z : Ω × (Fin t → Letter d) ↦ pad t z.2) := by
      apply measurable_pi_lambda
      intro i
      by_cases h : i < t
      · simp only [pad,dif_pos h]
        exact (measurable_pi_apply _).comp measurable_snd
      · simp only [pad,dif_neg h]; exact measurable_const
    have hh := (joint_iff_finite _).mpr hQ _ _ _ measurable_fst (recorded hm (t/2))
    unfold halfStep
    split_ifs
    · exact hh.2.1.prodMk (measurable_const.prodMk (hh.1.prodMk hh.2.2))
    · exact measurable_const.prodMk (measurable_const.prodMk (hh.1.prodMk hh.2.2))

theorem split_dec (hQ : FiniteHistory Q) (x : Memory Ω d) :
    dec (split Q hQ) x = halfStep Q x.2.1 x.1 x.2.2 := by
  have he : book (pad x.2.1 (fun i ↦ x.2.2 i.val)) (x.2.1/2) = book x.2.2 (x.2.1/2) :=
    agree fun i h ↦ dif_pos (show i < x.2.1 by omega)
  change halfStep Q x.2.1 x.1 (pad x.2.1 (fun i ↦ x.2.2 i.val)) = _
  unfold halfStep
  rw [he]

end Multi.Partial
end Saddle.Hard.Sample
