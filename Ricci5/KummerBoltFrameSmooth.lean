import Ricci5.KummerBoltFrameCoordinates

/-! # Smooth dependence on the normal radius at the bolt and at the axes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

@[local fun_prop] theorem ofreal {n : ℕ∞ω} : ContDiff ℝ n Complex.ofReal :=
  Complex.ofRealCLM.contDiff

@[fun_prop] theorem smooth_phase : ContDiff ℝ ∞ phase := by
  unfold phase
  fun_prop

@[fun_prop] theorem smooth_angle (d : Bool) : ContDiff ℝ ∞ (angle d) := by
  unfold angle
  cases d <;> simp <;> fun_prop

@[fun_prop] theorem smooth_den (d : Bool) : ContDiff ℝ ∞ (den d) := by
  unfold den
  cases d <;> simp <;> fun_prop

theorem smooth_point (e : den d x ≠ 0) : ContDiffAt ℝ ∞ (point d) x := by
  unfold point
  fun_prop (disch:=assumption)

variable [FlatShape]

theorem smooth_vector (e : den d x ≠ 0) (q : 0 < r) (v : Space4) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space4 => vector d z.1 z.2 v) (r,x) := by
  let p : ℝ × Space4 → C2 := fun z => point d z.2
  let z := (r,x)
  have u : ContDiffAt ℝ ∞ p z := (smooth_point e).comp z contDiffAt_snd
  have c : ContDiffAt ℝ ∞ (fun z => (CapMetric.weight (p z).1:ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (CapMetric.weight_smooth.contDiffAt.comp z u.fst)
  have k : (r:ℂ) ≠ 0 := by exact_mod_cast q.ne'
  have h : ContDiffAt ℝ ∞ (fun z : ℝ × Space4 => horizontal d z.1 z.2 v) z := by
    unfold horizontal
    have l : ContDiffAt ℝ ∞ (fun z : ℝ × Space4 => phase (-(z.2 3 + angle d z.2))) z := by
      fun_prop
    simp only [div_eq_mul_inv]
    exact (((contDiffAt_const.mul c).mul l).mul contDiffAt_const).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z contDiffAt_fst).inv k)
  have g : ContDiffAt ℝ ∞ (fun z => coefficient (p z)) z :=
    ((contDiffAt_const.mul u.snd).mul (Complex.conjCLE.contDiff.contDiffAt.comp z u.fst))
  have m : ContDiffAt ℝ ∞ (fun z : ℝ × Space4 => fibre d z.1 z.2 v) z := by
    unfold fibre
    fun_prop
  simp only [vector,div_eq_mul_inv]
  exact h.prodMk ((m.sub (g.mul h)).mul (c.inv (by exact_mod_cast (weight_pos (p z).1).ne')))

end Ricci5.BoltFrame
