import Saddle.Record

noncomputable section
namespace Saddle.Hard.Rotation
open Real MeasureTheory Topology Filter
open scoped ENNReal RealInnerProductSpace
variable {n m k d : ℕ} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
open Saddle.Hard.Sample.Frame
variable {e : V n} {t : ℕ} {v : GroupR m n → Fin d → V n}
variable {i : Fin m} {u : GroupR m n → V n}

def only (i : Fin m) (a : V n) : Bundle m n := fun j ↦ if j = i then a else 0
theorem move_only (i : Fin m) (a : V n) (g : GroupR m n) :
    move g (only i a) = only i a ↔ g i a = a := by
  constructor
  · intro h;simpa [move,only] using congrFun h i
  · intro h;funext j;by_cases he : j = i
    · subst j;simpa [move,only] using h
    · simp [move,only,he]

def pull (i : Fin m) (a : GroupR m n → V n) (x : GroupR m n) : V n :=
  (x i)⁻¹ (a x)
def extend (v : GroupR m n → Fin d → V n) (i : Fin m)
    (a : GroupR m n → V n) (x : GroupR m n) := prepend (pull i a x) (v x)

variable (S : State m n k d t e v)
variable {a : GroupR m n → V n}

theorem pull_meas (i : Fin m) (hm : Measurable a) : Measurable (pull i a) :=
  act (measurable_pi_apply i).inv hm

theorem pull_eq (i : Fin m) (x g : GroupR m n) (ha : a (g*x) = a x)
    (hg : g i (a x) = a x) : pull i a (g*x) = pull i a x := by
  apply ((g*x) i).injective
  change (g i*x i) ((g i*x i)⁻¹ (a (g*x))) = (g i*x i) ((x i)⁻¹ (a x))
  rw [appinv,app_mul,appinv,hg,ha]

include S

theorem State.gain (i : Fin m) (hm : Measurable a)
    (ha : Known (recAt t e v) a) :
    Ready (recAt t e (extend v i a)) ∧
    Known (recAt t e (extend v i a)) (extend v i a) := by
  let f := fun x ↦ only i (a x)
  have hf : Measurable f := by
    apply measurable_pi_lambda;intro j
    by_cases hj : j = i
    · simpa [f,only,hj] using hm
    · simp only [f,only,if_neg hj];exact measurable_const
  have hh : Known (recAt t e v) f := fun x g h ↦ congrArg (only i) (ha x g h)
  let r := add (recAt t e v) f
  have hr : Ready r := S.ready.attach hf (Or.inl hh)
  have hp : Known r (pull i a) := fun x g h ↦
    pull_eq i x g (ha _ _ h.1) ((move_only _ _ _).mp h.2)
  let b := fun (x : GroupR m n) (j : Fin m) ↦ x j (pull i a x)
  have hm' : Measurable b := measurable_pi_lambda _ fun j ↦
    act (measurable_pi_apply j) (pull_meas i hm)
  have hb : equivariant r b := by
    intro x g h;funext j;unfold b;rw [hp _ _ h];rfl
  have he : recAt t e (extend v i a) = add r b := by
    funext x g;apply propext;constructor
    · intro h
      have h' : recAt t e v x g := fun j ↦
        ⟨fun l ↦ (h j).1 l.succ,(h j).2⟩
      have hb' : move g (b x) = b x := funext fun j ↦ (h j).1 0
      refine ⟨⟨h', (move_only _ _ _).mpr ?_⟩,hb'⟩
      have hh' : g i (x i ((x i)⁻¹ (a x))) = x i ((x i)⁻¹ (a x)) := congrFun hb' i
      simpa only [appinv] using hh'
    · rintro ⟨⟨h,_⟩,hb'⟩ j
      refine ⟨?_,(h j).2⟩
      intro l;cases l using Fin.cases with
      | zero => exact congrFun hb' j
      | succ l => exact (h j).1 l
  rw [he]
  refine ⟨hr.attach hm' (Or.inr hb),?_⟩
  intro x g h
  unfold extend
  rw [hp x g h.1,S.known x g h.1.1]

omit S in
theorem kept (i : Fin m) (x g : GroupR m n)
    (h : recAt t e (extend v i (shift v i u t e)) x g) : g i (u x) = u x := by
  let a := shift v i u t e x
  have hh : g i (x i ((x i)⁻¹ a)) = x i ((x i)⁻¹ a) := (h i).1 0
  rw [appinv] at hh
  exact dir_keeps (v:=images v i x) (w:=extra t e i x) (g i) (fun j ↦ (h i).1 j.succ)
    (h i).2 hh
end Saddle.Hard.Rotation
