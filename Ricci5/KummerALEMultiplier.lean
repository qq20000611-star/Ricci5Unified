import Ricci5.KummerALETrim

/-! # Compact right inverse of the physical moment at each regular period -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice

variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

variable {B : ℝ → ℝ} {A : ℝ → Spin}

open AngularForms.FrameJet
variable {f g : ℝ → ℝ} {U W : ℝ → Spin} {z : ℝ}

open Kummer.PeriodFrame

def radius (v : Spin) := Real.sqrt (magnitude v)
def trimFactor (a : ℝ) := Real.pi^2 / radialModelMass a (coreCut a)
def inject (v u : Spin) :=
  trimmed (radius v) (trimFactor (radius v) • localAxes (lift v) u)

theorem trimFactor_bound (ha : 0 < a) :
    trimFactor a ∈ Ioc (0:ℝ) (1296/65) := by
  have g := trim_lower ha
  have k := shellMass_pos.trans_le g
  unfold trimFactor
  refine ⟨by positivity,(div_le_iff₀ k).mpr ?_⟩
  unfold shellMass at g
  linarith

theorem trim_projection (h : regular v) (u : Spin) :
    project v (trimmed (radius v) (trimFactor (radius v) • u)) = world (lift v) u := by
  apply project_eq
  intro w
  have i := Real.sqrt_pos.mpr h.positive
  rw [radius,trim_gram i,dotProduct_smul,smul_eq_mul,trimFactor,←mul_assoc,
    mul_div_cancel₀ _ (shellMass_pos.trans_le (trim_lower i)).ne']

theorem project_inject (h : regular v) (u : Spin) :
    project v (inject v u) = u := by
  rw [inject,trim_projection h,world_local (lift_unit h)]

theorem inject_support (h : regular v) (e : 6*radius v ≤ rad (radius v^2) (x 0)) :
    inject v u x = 0 := trimmed_zero (Real.sqrt_pos.mpr h.positive) e

theorem inject_integrable (h : regular v) (u : Spin) :
    Testable (radius v) (inject v u) := trim_integrable (Real.sqrt_pos.mpr h.positive) _

theorem inject_zero (v : Spin) : inject v 0 = 0 := by
  have e : pure 0 = 0 := by ext <;> simp [pure,imaginary]
  have t : tensor 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tensor]
  funext x
  simp [inject,trimmed,localAxes,e,TT,mode,t,inBasis]

theorem core_integrable {T : ℝ → Spin} (h : ∀ y, regular (A y)) (d : ContDiff ℝ 2 A)
    (k : DifferentiableAt ℝ T t) (e : T t = A z) (c : ℝ) :
    Testable (radius (A z)) (coreForce A T z t c) := by
  have g : regular (T t) := e.symm ▸ h z
  have a := (h z).positive
  exact baseline_integrable (Real.sqrt_pos.mpr a)
    (Eventually.of_forall fun y => area_rate (h y) (d.differentiable (by norm_num) y))
    (tangent_rate h d z) (area_rate g k) (congrArg magnitude e) (Real.sq_sqrt a.le).symm c (spin T)

end Ricci5.ALE
