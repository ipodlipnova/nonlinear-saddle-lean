import Saddle.TwistedInfo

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
open Saddle.Quadratic Saddle.Energy Finset
variable {q c : ℝ} {B : Shape}

variable {v' : GroupR (m+1) n → Fin d → V n} {x g : GroupR (m+1) n}

theorem source_fix (q : ℝ) (hg : recAt (t+1) e v' x g) :
    forcing q e (g*x) = forcing q e x := by
  apply (rows (m+1) n).injective
  rw [forcing,forcing,rows_join,rows_join,move_mul]
  funext i
  by_cases hi : i.val = 0
  · have hh := (hg i).2
    simp only [extra,part,hi,Nat.zero_lt_succ,if_true] at hh
    simp only [move,src,if_pos hi,map_smul,hh]
  · simp [move,src,hi]

theorem links_fix {a : Bundle (m+1) n}
    (ha : ∀ i, canonical t e (v' x) i (a i)) (hg : recAt (t+1) e v' x g) :
    move g (move x (skewL q m n a)) = move x (skewL q m n a) := by
  funext i
  change g i (x i (up q a i - down q a i)) = x i (up q a i - down q a i)
  rw [map_sub,map_sub]
  congr 1
  · unfold up
    split
    next hi =>
      rw [map_smul,map_smul,(ha _).transfer hg (by simp;omega)]
    · simp
  · unfold down
    split
    next hi =>
      rw [map_smul,map_smul,(ha _).transfer hg (by simp;omega)]
    · simp

theorem coupling_fix {a : GroupR (m+1) n → V ((m+1)*n)}
    (ha : Known (recAt t e v') a)
    (hf : ∀ i, fixedAt (recAt t e v') i (fun x ↦ rows (m+1) n (a x) i)) :
    Known (recAt (t+1) e v') (fun x ↦ coupling q x (a x)) := by
  intro x g hg
  have hh := advance_le x g hg
  have hp : parts (g*x) (a (g*x)) = parts x (a x) := by
    funext i
    exact pull_eq (a:=fun x ↦ rows (m+1) n (a x) i) i x g
      (by rw [ha x g hh]) (hf i x g hh)
  apply (rows (m+1) n).injective
  dsimp only
  rw [coupling_app,coupling_app,hp,rows_join,rows_join,move_mul]
  exact links_fix (a:=parts x (a x)) (fun i ↦ (hf i).canonical x) hg

theorem stepR (B : Shape) (hq : 0 < q) (hl : q < 1)
    (hc : 2*q/(1-q^2) = zval B) (e : V n) :
    localStep (fun x : GroupR (m+1) n ↦ fullInfo (taskR B hq hl hc e x))
      e (argL B) (argR B) := by
  intro d t w z hz hL hR x g h
  have h₁ := coupling_fix (q:=q) (a:=fun x ↦ leftArg B (z x))
    (fun x g h ↦ congrArg (leftArg B) (hz x g h)) hL x g h
  have h₂ := coupling_fix (q:=q) (a:=fun x ↦ rightArg B (z x))
    (fun x g h ↦ congrArg (rightArg B) (hz x g h)) hR x g h
  dsimp only at h₁ h₂ ⊢
  rw [infoR,infoR,source_fix q h,h₁,h₂,hz x g (advance_le x g h)]
end Saddle.Hard.Rotation

