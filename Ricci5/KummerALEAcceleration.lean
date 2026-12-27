import Ricci5.KummerALESpin

/-! # Material acceleration after projection onto the three parallel factors -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

def acceleration (b m d dm : ℝ) (u dv : Spin) : Mat4 :=
  (dm • tensor (velocity b d u) + m • tensor dv) +
    (material (drift b m d u) (shear b m d u) - shear b m d u * shear b m d u)

theorem acceleration_components (b m d dm : ℝ) (u dv : Spin) :
    coefficient (acceleration b m d dm u dv) =
      dm • velocity b d u + m • (dv - crossProduct3 u (velocity b d u)) := by
  rw [acceleration,coefficient_add,connection_term,coefficient_add,coefficient_smul,
    coefficient_smul,recover,recover,sub_eq_add_neg,smul_add,add_assoc]

/-- dz, dt denote the rates of b, and uz, ut the two angular velocities. -/
def forcing (b dz dt V : ℝ) (uz ut dv : Spin) :=
  velocity b dt ut - (dv - crossProduct3 uz (velocity b dz uz)) - V • velocity b dz uz

def baseline (b m dz dt dm V : ℝ) (uz ut dv : Spin) :=
  shear b m dt ut - acceleration b m dz dm uz dv - V • shear b m dz uz

theorem baseline_components (b m dz dt dm V : ℝ) (uz ut dv : Spin) :
    coefficient (baseline b m dz dt dm V uz ut dv) =
      m • forcing b dz dt V uz ut dv - dm • velocity b dz uz := by
  rw [baseline,coefficient_sub,coefficient_sub,acceleration_components,first,first,
    coefficient_smul,coefficient_smul,coefficient_smul,recover,recover,forcing,
    smul_sub,smul_sub,smul_comm m V]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def tailRate (b r d : ℝ) := d/r^4*(1-2*b^2/r^4)

def residual (a dz dt V : ℝ) (uz ut dv : Spin) (r : ℝ) :=
  baseline (a^2) (modeAmplitude a r) dz dt (tailRate (a^2) r dz) V uz ut dv

theorem adapted (a dz d : ℝ) (u : Spin) (x : Space4) (e : d = modeAmplitude a (x 0)) :
    shear (a^2) d dz u = tensorMode a (velocity (a^2) dz u) x := by
  rw [first,tensor_eq,e,tensorMode]

end Ricci5.ALE
