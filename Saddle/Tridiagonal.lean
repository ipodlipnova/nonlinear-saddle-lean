import Saddle.Blocks

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}
open Saddle.Hard.Sample Saddle.Resisting Saddle.Oracle Saddle.Simulation
local instance TridiagonalMs (j : ℕ) : MeasurableSpace (Pt j) := borel (Pt j)
local instance TridiagonalBs (j : ℕ) : BorelSpace (Pt j) := ⟨rfl⟩
variable {D T : ℕ} {p : Rules D}
open Saddle.Quadratic Saddle.Energy Finset
variable {q c : ℝ} {B : Shape}

/-- Each of the four blocks acts by a scalar matrix on the layers.
Only entries in the three central diagonals are read. -/
abbrev Coeff (m : ℕ) := Fin m → Fin m → ℝ
structure Band (m : ℕ) where
  xx : Coeff m
  xy : Coeff m
  yx : Coeff m
  yy : Coeff m
  bx : ℝ
  by' : ℝ
  constant : ℝ

def applyBand (A : Coeff m) (a : Bundle m n) : Bundle m n :=
  fun i ↦ ∑ j, if i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 then A i j • a j else 0
def anchor (e : V n) (m : ℕ) : Bundle m n := fun i ↦ if i.val = 0 then e else 0
def edge (e : V n) (x : GroupR m n) := (parts x).symm (anchor e m)
def linearPart (A : Coeff m) (x : GroupR m n) (a : V (m*n)) :=
  (parts x).symm (applyBand A (parts x a))

/-- The two vectors are the signed affine responses. The value is obtained by
integrating the corresponding field along the segment from zero to the query. -/
def bandInfo (H : Band m) (e : V n) (x : GroupR m n) (z : Pt (m*n)) : ℝ × Pt (m*n) :=
  let u := H.bx • edge e x
  let v := H.by' • edge e x
  let r := linearPart H.xx x z.fst + linearPart H.xy x z.snd + u
  let s := linearPart H.yx x z.fst + linearPart H.yy x z.snd + v
  (H.constant + (⟪r+u,z.fst⟫ - ⟪s+v,z.snd⟫)/2,pair r s)

def rowX (z : Pt (m*n)) := rows m n z.fst
def rowY (z : Pt (m*n)) := rows m n z.snd

theorem band_known (A : Coeff m) {a : GroupR m n → V (m*n)}
    (ha : Known (recAt t e v) a)
    (hf : ∀ i, fixedAt (recAt t e v) i (fun x ↦ rows m n (a x) i)) :
    Known (recAt (t+1) e v) (fun x ↦ linearPart A x (a x)) := by
  intro x g hg
  have hh := advance_le x g hg
  have hp : parts (g*x) (a (g*x)) = parts x (a x) := by
    funext i
    exact pull_eq (a:=fun x ↦ rows m n (a x) i) i x g (by rw [ha x g hh]) (hf i x g hh)
  apply (rows m n).injective
  simp only [linearPart,hp,rows_join,move_mul]
  funext i
  simp only [move,applyBand,map_sum]
  apply sum_congr rfl
  intro j _
  split
  next h =>
    rw [map_smul,map_smul]
    exact congrArg (A i j • ·) (((hf j).canonical x).transfer hg h.1)
  · simp

theorem edge_known (e : V n) (v : GroupR m n → Fin d → V n) (t : ℕ) :
    Known (recAt (t+1) e v) (edge e) := by
  intro x g hg
  apply (rows m n).injective
  rw [edge,edge,rows_join,rows_join,move_mul]
  funext i
  by_cases hi : i.val = 0
  · simpa only [move,anchor,extra,part,hi,Nat.zero_lt_succ,if_true] using (hg i).2
  · simp [move,anchor,hi]

theorem band_step (H : Band m) (e : V n) :
    localStep (bandInfo H e) e rowX rowY := by
  intro d t w z hz hL hR x g h
  have h₁ (A : Coeff m) := band_known A (a:=fun x ↦ (z x).fst)
    (fun x g h ↦ congrArg WithLp.fst (hz x g h)) hL x g h
  have h₂ (A : Coeff m) := band_known A (a:=fun x ↦ (z x).snd)
    (fun x g h ↦ congrArg WithLp.snd (hz x g h)) hR x g h
  dsimp only [bandInfo] at h₁ h₂ ⊢
  rw [h₁,h₁,h₂,h₂,edge_known e w t x g h,hz x g (advance_le x g h)]

theorem band_meas (H : Band m) (e : V n) :
    Measurable (fun z : GroupR m n × Pt (m*n) ↦ bandInfo H e z.1 z.2) := by
  have hf : Measurable (fun z : GroupR m n × Pt (m*n) ↦ z.2.fst) :=
    (WithLp.continuous_fst 2 _ _).measurable.comp measurable_snd
  have hs : Measurable (fun z : GroupR m n × Pt (m*n) ↦ z.2.snd) :=
    (WithLp.continuous_snd 2 _ _).measurable.comp measurable_snd
  have he : Measurable (fun z : GroupR m n × Pt (m*n) ↦ edge e z.1) :=
    join_meas measurable_fst (measurable_const (a:=anchor e m))
  have hl (A : Coeff m) {a : GroupR m n × Pt (m*n) → V (m*n)} (ha : Measurable a) :
      Measurable (fun z ↦ linearPart A z.1 (a z)) := by
    have hc : Continuous (applyBand (n:=n) A) := by
      apply continuous_pi
      intro i
      unfold applyBand
      apply continuous_finsetSum
      intro j _
      split <;> fun_prop
    exact join_meas measurable_fst (hc.measurable.comp (parts_meas measurable_fst ha))
  have hu := (measurable_const (a:=H.bx)).smul he
  have hv := (measurable_const (a:=H.by')).smul he
  have hr := ((hl H.xx hf).add (hl H.xy hs)).add hu
  have ht := ((hl H.yx hf).add (hl H.yy hs)).add hv
  exact (measurable_const.add (((scalar (hr.add hu) hf).sub (scalar (ht.add hv) hs)).div_const 2)).prodMk
    ((WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hr.prodMk ht))
end Saddle.Hard.Rotation

