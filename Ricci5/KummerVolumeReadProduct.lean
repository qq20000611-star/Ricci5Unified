import Ricci5.KummerVolumeReadArea

/-! # Product measure in material coordinates with no regularity assumption on the integrand -/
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

def fixed : Measure EulerShell := conic.prod angularLaw

def equiv (ha : 0 < a) : EulerShell ≃ᵐ EulerShell :=
  (radialEquiv ha).prodCongr (MeasurableEquiv.refl EulerAngles)

theorem mapped (ha : 0 < a) : (metricEndVolume a a).map (equiv ha) = fixed := by
  have f : metricEndVolume a a = (curved a).prod angularLaw := by
    rw [endVolume_eq ha le_rfl,curved,prod_withDensity_left (by unfold radialMass; fun_prop)]
    rfl
  rw [f]
  change Measure.map (Prod.map (radialEquiv ha) id) _ = _
  have : SFinite (curved a) := by unfold curved; infer_instance
  rw [← Measure.map_prod_map _ _ (radialEquiv ha).measurable measurable_id,push ha,Measure.map_id]
  rfl

theorem image (ha : 0 < a) (m : y ∈ regularBox a) :
    coords (equiv ha y) = fromEuler a (coords y) := by
  have e : equiv ha y = (discRoot a y.1,y.2) :=
    Prod.ext (radial_apply ha m.1) rfl
  rw [e]
  rfl

theorem integral (ha : 0 < a) (F : Space4 → ℝ) :
    (∫ y, F (fromEuler a (coords y)) ∂metricEndVolume a a) = ∫ y, F (coords y) ∂fixed := by
  rw [← mapped ha,integral_map_equiv]
  apply integral_congr_ae
  filter_upwards [ae_box ha] with y m
  rw [image ha m]

theorem integrable (ha : 0 < a) (F : Space4 → ℝ) :
    Integrable (fun y => F (fromEuler a (coords y))) (metricEndVolume a a) ↔
      Integrable (fun y => F (coords y)) fixed := by
  rw [← mapped ha,integrable_map_equiv]
  apply integrable_congr
  filter_upwards [ae_box ha] with y m
  simp only [Function.comp_apply,image ha m]

end Ricci5.VolumeRead
