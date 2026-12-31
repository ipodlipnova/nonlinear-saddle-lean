import Saddle.TraceUniform
import Saddle.FullUpper
import Saddle.Separation

noncomputable section
namespace Saddle.Oracle.Trace
open Saddle.Energy Saddle.Budgets
variable {U Ω S T V W : Type} [TopologicalSpace U] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace V] [TopologicalSpace W]
variable {O : System Ω U} {K D R : Bill} {P Q M N c s t : ℝ} {a b : Bool} {d : ℕ}

open Real Saddle.Normalization
variable {X Y : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

namespace Separate
open Instance

theorem readP (A : Params) : Reads (fun _ : Unit ↦ p (X := X) (Y := Y) A) := by
  constructor
  intro T _ f z _ hz
  exact (Read.query (raw X Y A) 0 (z := fun a ↦ pair (unscale A.μx (z a)) 0)
    (by unfold unscale pair; fun_prop)).map
    (fun x ↦ (1/√A.μx) • x.2.fst - z x.1) (by fun_prop)

theorem readQ (A : Params) : Reads (fun _ : Unit ↦ q (X := X) (Y := Y) A) := by
  constructor
  intro T _ f z _ hz
  exact (Read.query (raw X Y A) 1 (z := fun a ↦ pair 0 (unscale A.μy (z a)))
    (by unfold unscale pair; fun_prop)).map
    (fun x ↦ (1/√A.μy) • x.2.snd - z x.1) (by fun_prop)

theorem readG (A : Params) : Linked (link (X := X) (Y := Y) A) := by
  constructor
  intro T _ x y hx hy
  exact (Read.query (raw X Y A) 2
    (z := fun a ↦ pair (unscale A.μx (x a)) (unscale A.μy (y a)))
    (by unfold unscale pair; fun_prop)).map
    (fun z ↦ pair ((1/√A.μx) • z.2.fst) ((1/√A.μy) • z.2.snd)) (by unfold pair; fun_prop)

theorem solve (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    Gets (raw X Y A) (scale (restarts ε) (bound A)) fun _ : Unit ↦ fun w z ↦
      ∀ r, SaddleAt w.objective r → distance A z r ≤ ε * distance A u r := by
  apply (((readG A).uniform (readP A) (readQ A)).accuracy hε
    (u := fun _ ↦ toScaled A u) continuous_const).map (fun v ↦ fromScaled A v.2)
      (by unfold fromScaled pair unscale; fun_prop)
  intro _ w v hv z hz
  obtain ⟨r, hr⟩ := (link A).root (p A) (q A) w
  rw [(w.strict r hr).unique.2 z hz]
  exact distance_original A u v r (hv r hr)

theorem simultaneous (A : Params) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    ∃ program : Plan (Pair X Y) (Pair X Y), Regular (fun _ : Unit ↦ program) ∧ ∀ w : Instance X Y A,
      let o := oracle A w
      let z := program.run o
      (∀ r, SaddleAt w.objective r → distance A z r ≤ ε * distance A u r) ∧
      (program.count o 0 : ℝ) ≤ restarts ε * (factor 4 * √(A.Lf/A.μx)) ∧
      (program.count o 1 : ℝ) ≤ restarts ε * (factor 4 * √(A.Lg/A.μy)) ∧
      (program.count o 2 : ℝ) ≤ restarts ε *
        (3 * factor 4 * originalTarget A.μx A.μy A.Lxx A.Lyy A.Lxy) := by
  obtain ⟨p,rp,hp⟩ := solve A hε u
  obtain ⟨h0,h1,h2⟩ := coordinates A
  let program := p ()
  have h := hp ()
  refine ⟨program, rp.pre (f := fun _ : Unit ↦ ()) continuous_const, fun w ↦ ?_⟩
  obtain ⟨he,hc⟩ := h w
  simp only [scale] at hc
  rw [← h0, ← h1, ← h2]
  exact ⟨he,hc 0,hc 1,hc 2⟩


end Separate

namespace Joint
open Full

theorem readF (B : Shape) : Linked (link (X := X) (Y := Y) B) := by
  constructor
  intro T _ x y hx hy
  exact (Read.query (oracle (X := X) (Y := Y) B) 2
    (z := fun a ↦ pair (unscale B.μx (x a)) (unscale B.μy (y a)))
    (by unfold unscale pair; fun_prop)).map
    (fun z ↦ pair ((1/√B.μx) • z.2.fst - x z.1)
      ((1/√B.μy) • z.2.snd - y z.1)) (by unfold pair; fun_prop)

theorem solve (B : Shape) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    Gets (oracle B) (scale (restarts ε) (budget (factor 4) 0 0 (coeff B) 0 0 (price 2)))
      fun _ : Unit ↦ fun w z ↦ ∀ r, SaddleAt w.F r →
        distance B.params z r ≤ ε * distance B.params u r := by
  have h := (readF B (X := X) (Y := Y)).uniform (Reads.zero (S := Unit) _ X) (Reads.zero _ Y)
  apply (h.accuracy hε (u := fun _ ↦ toScaled B.params u) continuous_const).map
    (fun v ↦ fromScaled B.params v.2) (by unfold fromScaled pair unscale; fun_prop)
  intro _ w v hv z hz
  obtain ⟨r,hr⟩ := (link B).root (Term.zero (oracle B) X) (Term.zero (oracle B) Y) w
  rw [(w.strict r hr).unique.2 z hz]
  exact distance_original B.params u v r (hv r hr)

theorem upper (B : Shape) {ε : ℝ} (hε : 0 < ε) (u : Pair X Y) :
    ∃ program : Plan (Pair X Y) (Pair X Y), Regular (fun _ : Unit ↦ program) ∧ ∀ w : Full X Y B,
      let z := program.run (fun _ ↦ w.reply)
      (∀ r, SaddleAt w.F r → distance B.params z r ≤ ε * distance B.params u r) ∧
      (program.total w.reply : ℝ) ≤ restarts ε * (12 * factor 4 * complexity B) := by
  obtain ⟨p,rp,hp⟩ := solve B hε u
  let program := p ()
  have h := hp ()
  refine ⟨program, rp.pre (f := fun _ : Unit ↦ ()) continuous_const, fun w ↦ ⟨(h w).1, ?_⟩⟩
  rw [Plan.total_eq, Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum (fun i _ ↦ (h w).2 i))
  rw [Fin.sum_univ_three]
  simp [scale,budget,price]
  have h1 := mul_le_mul_of_nonneg_left (coeff_le B) (zero_le_one.trans (factor_one 4))
  exact mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) (Nat.cast_nonneg _)


end Joint

end Saddle.Oracle.Trace

