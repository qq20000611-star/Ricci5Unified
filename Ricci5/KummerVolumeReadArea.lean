import Ricci5.KummerVolumeReadCoordinate

/-! # Exact phase-independent radial Jacobian in the material variables -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.VolumeRead

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

def radialMass (r : ℝ) := ENNReal.ofReal (Real.pi^2*r^3)
def axialMass (w : ℝ) := ENNReal.ofReal (Real.pi^2*w/2)
def conic := (volume.restrict (Ioi (0:ℝ))).withDensity axialMass
def curved (a : ℝ) := (volume.restrict (Ioi a)).withDensity radialMass

theorem push (ha : 0 < a) : (curved a).map (radialEquiv ha) = conic := by
  refine Measure.ext_of_lintegral _ fun F m => ?_
  have c : Measurable axialMass := by unfold axialMass; fun_prop
  have d : Measurable radialMass := by unfold radialMass; fun_prop
  rw [lintegral_map m (radialEquiv ha).measurable,curved,conic,
    lintegral_withDensity_eq_lintegral_mul _ d (g:=fun x => F (radialEquiv ha x)) (m.comp (radialEquiv ha).measurable),
    lintegral_withDensity_eq_lintegral_mul _ c m,← range ha]
  have k (r : ℝ) (h : r ∈ Ioi a) :
      HasDerivWithinAt (radialEquiv ha) (2*r^3/discRoot a r) (Ioi a) r := by
    exact (disc_deriv ha h).hasDerivWithinAt.congr (fun _ p => radial_apply ha p)
      (radial_apply ha h)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi k
    (radialEquiv ha).injective.injOn]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r h
  have s := disc_pos ha h
  have p := ha.trans h
  simp only [Pi.mul_apply,radial_apply ha h,← mul_assoc,axialMass,radialMass,
    abs_of_pos (show 0 < 2*r^3/discRoot a r by positivity),← ENNReal.ofReal_mul (by positivity :
    0 ≤ 2*r^3/discRoot a r)]
  congr 2
  field_simp

end Ricci5.VolumeRead
