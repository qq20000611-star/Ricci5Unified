import Ricci5.KummerBoltFramePeriod
import Ricci5.KummerBoltFrameSmooth

/-! # A partition in the squared half-angle regularizes both polar axes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

def normal (a : ℝ) (x : Space4) : Space4 := ![x 0 * smoothDisc a (x 0),x 1,x 2,x 3]

theorem normal_eq (m : a < u.1) :
    normal a (normalPoint a u) = ALE.fromEuler a (coords u) := by
  have w := discRoot_factored a (show 0 ≤ normalS a u.1 from Real.sqrt_nonneg _)
  rw [normalR_S m.le] at w
  funext i
  fin_cases i
  · exact w.symm
  all_goals rfl

theorem normal_smooth (h : 0 < a) : ContDiff ℝ ∞ (normal a) := by
  have f : ContDiff ℝ ∞ (smoothDisc a) :=
    ContDiff.sqrt (by unfold normalR; fun_prop) (fun s => (smoothDisc_argument h s).ne')
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 0).mul (f.comp (contDiff_apply ℝ ℝ 0))
  all_goals simp [normal]; fun_prop

def raw (F : Probe) (d : Bool) (a : ℝ) (x : Space4) : Mat4 :=
  inspect F d (normalR a (x 0)) (normal a x)

def χ (x : Space4) := Real.smoothTransition (2 * (den false x)^2 - 1/2)

def result (F : Probe) (a : ℝ) (x : Space4) :=
  χ x • raw F false a x + (1-χ x) • raw F true a x

theorem Same.result_eq (e : Same x y) (F : Probe) (a : ℝ) :
    result F a x = result F a y := by
  have g : Same (normal a x) (normal a y) :=
    ⟨congrArg (fun s => s * smoothDisc a s) e.w,e.θ,e.φ,e.ψ⟩
  simp only [result,χ,den,e.θ,raw,e.w,g.read]

end Ricci5.BoltFrame
