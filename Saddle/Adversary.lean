import Saddle.Transport

noncomputable section
namespace Saddle.Hard
open Real Filter Finset Saddle.Chain Saddle.Curvature
open scoped Topology RealInnerProductSpace

open Saddle.Oracle Saddle.Resisting Saddle.Normalization
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {B : Shape} {μ ν L H : ℝ} {F : E → E → ℝ} {g h : E → E → E}


/-- Actual observations in the units of the original problem. -/
def observations (w : Full E E B) (ask : History E → Point E) : ℕ → History E
  | 0 => []
  | t+1 =>
    let past := observations w ask t
    let q := ask past
    (q,w.F q.fst q.snd,w.reply q) :: past

def decode (B : Shape) (l : History E) : History E :=
  l.map (fun r ↦ (fromScaled B.params r.1,r.2.1,toScaled B.params r.2.2))

def encode (B : Shape) (ask : History E → Point E) (l : History E) :=
  toScaled B.params (ask (decode B l))

omit [CompleteSpace E] in
theorem inverse_scale (B : Shape) (p : Point E) :
    fromScaled B.params (toScaled B.params p) = p := by
  have hx := (sqrt_pos_of_pos B.params.hx).ne'
  have hy := (sqrt_pos_of_pos B.params.hy).ne'
  apply same_pair <;> simp [toScaled, fromScaled, pair, unscale, smul_smul, hx, hy]

variable (hf : Good (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy)) F g h)
    (R : Bases E)

theorem agree (ask : History E → Point E) (T : ℕ) :
    decode B (history (fn F) (op g h) (encode B ask) R T) =
    observations (hf.realize R) ask T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [history,observations]
    simp only [encode,decode,List.map_cons,inverse_scale]
    unfold decode at ih
    rw [ih]
    rfl

theorem good_saddle (p : Point E) (hp : op g h p = 0) :
    StrictAt B.params (hf.realize R).F (fromScaled B.params (rotate R p)) := by
  let w := hf.realize R
  let r := rotate R p
  let z := fromScaled B.params r
  have he : w.reply z = 0 := by
    change toScaled B.params (rotate R (op g h ((rotate R).symm (toScaled B.params z)))) = 0
    unfold z r
    rw [round_trip,LinearIsometryEquiv.symm_apply_apply,hp,map_zero]
    apply same_pair <;> simp [toScaled,pair]
  have hx : w.gx z.fst z.snd = 0 := congrArg (fun v : Point E ↦ v.fst) he
  have hy : w.gy z.fst z.snd = 0 := congrArg (fun v : Point E ↦ v.snd) he
  intro x y
  have hu := (w.modelX z.snd z.fst x).1
  have hv := (w.modelY z.fst z.snd y).1
  dsimp only at hu hv
  rw [hx,inner_zero_left,add_zero] at hu
  rw [hy,inner_zero_left,add_zero] at hv
  change w.F z.fst y + B.μy/2*‖y-z.snd‖^2 ≤ w.F z.fst z.snd ∧ _
  exact ⟨by linarith only [hv],hu⟩

def HardAt (B : Shape) (ε : ℝ) (T : ℕ) :=
  ∃ d : ℕ, ∀ ask out : History (V d) → Point (V d),
    ∃ (w : Full (V d) (V d) B) (r : Point (V d)), StrictAt B.params w.F r ∧
      ε * distance B.params 0 r < distance B.params (out (observations w ask T)) r

theorem Witness.hard {ε : ℝ} {T : ℕ}
    (hw : Witness (B.Lx/B.μx) (B.Ly/B.μy) (B.Lxy/√(B.μx*B.μy)) ε T) (he : 0 ≤ ε) :
    HardAt B ε T := by
  obtain ⟨d,f,u,v,p,x,y,hf',hp,hx,hy,hd,hc,ht⟩ := hw
  refine ⟨d,?_⟩
  intro ask out
  have ht' : ε^2*((∑ i ∈ range d, x i ^2) + ∑ i ∈ range d, y i ^2) <
      (∑ i ∈ Ico (2*T) d, x i^2) + ∑ i ∈ Ico (2*T) d, y i^2 := by
    unfold Tail at ht
    linarith only [ht,show 0 ≤ ε^2*((∑ i ∈ range d, x i ^2) + ∑ i ∈ range d, y i ^2) by positivity]
  obtain ⟨R',hr⟩ := relative_failure T hd (fn f) (op u v) (encode B ask) (encode B out)
    hc p x y hx hy ε he ht'
  refine ⟨hf'.realize R',_,good_saddle hf' R' p hp,?_⟩
  unfold encode at hr
  rw [show decode B (history (fn f) (op u v) (fun l ↦ toScaled B.params (ask (decode B l))) R' T)
    = _ from agree hf' R' ask T] at hr
  rw [← distance_scaled,← distance_scaled,round_trip,
    show toScaled B.params (0 : Point (V d)) = 0 from by apply same_pair <;> simp [toScaled,pair],
    zero_sub,norm_neg]
  exact hr

end Saddle.Hard
