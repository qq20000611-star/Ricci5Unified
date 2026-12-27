import Ricci5.KummerALEPhase

/-! # Thermal projection in the fixed physical period axes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer.PeriodFrame
open scoped Quaternion
variable {q p : ℍ} {Q : ℝ → ℍ} {A : ℝ → Spin} {U : ℝ → Spin} {B f : ℝ → ℝ}

variable {T : ℝ → Spin} {z : ℝ}

def testAxis (i : Fin 3) : Spin := Pi.single i 1

def project (v : Spin) (G : Space4 → Mat4) : Spin :=
  world (lift v) (fun i => moment (Real.sqrt (magnitude v)) (testAxis i) G / Real.pi^2)

def coreForce (A T : ℝ → Spin) (z t V : ℝ) :=
  horizontalTerm (area A) (spin A) (area T) (spin T) V z t

theorem project_eq {v : Spin} (G : Space4 → Mat4) (u : Spin)
    (e : ∀ w, moment (Real.sqrt (magnitude v)) w G = Real.pi^2 * (w ⬝ᵥ u)) :
    project v G = world (lift v) u := by
  unfold project
  congr 1
  funext i
  rw [e,testAxis,single_dotProduct,one_mul,mul_div_cancel_left₀ _ (by positivity)]


theorem thermal (h : ∀ y, regular (A y)) (d : ContDiff ℝ 2 A)
    (k : DifferentiableAt ℝ T t) (e : T t = A z) (V : ℝ) :
    project (A z) (coreForce A T z t V) =
      deriv T t - deriv (deriv A) z - V • deriv A z := by
  have g : regular (T t) := e.symm ▸ h z
  have a := (h z).positive
  have l : area A z = Real.sqrt (magnitude (A z)) ^ 2 := (Real.sq_sqrt a.le).symm
  have n : area T t = area A z := congrArg magnitude e
  have r := cancellation (Real.sqrt_pos.mpr a)
    (Eventually.of_forall fun y => area_rate (h y) (d.differentiable (by norm_num) y))
    (tangent_rate h d z) (area_rate g k) n l V (spin T)
  refine (project_eq (v:=A z) _ _ r).trans ?_
  rw [←l,forcing,world_sub,world_sub,world_mul,
    ←phase_first g k,←phase_first (h z) (d.differentiable (by norm_num) z),←phase_second h d z]
  have eq : attitude T t = lift (A z) := congrArg lift e
  unfold tangent direction
  rw [eq,n]
  rfl

end Ricci5.ALE
