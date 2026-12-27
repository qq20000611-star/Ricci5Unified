import Ricci5.EguchiHansonEulerSupport

/-! On the open box, the geometric measure is the Euler density
times Lebesgue measure. The identity is valid for Bochner integrals. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm

open scoped ENNReal
def coords (y : EulerShell) : Space4 := ![y.1,y.2.1,y.2.2.1,y.2.2.2]
def boxDensity (y : EulerShell) := y.1^3*Real.sin y.2.1/8

variable {a : ℝ}
theorem coords_chart {y : EulerShell} (m : y∈regularBox a) : coords y∈chart a := ⟨m.1,m.2.1⟩

theorem open_box (a : ℝ) : IsOpen (regularBox a) :=
  isOpen_Ioi.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))

theorem box_density_pos (ha : 0<a) {y : EulerShell} (m : y∈regularBox a) : 0<boxDensity y :=
  div_pos (mul_pos (pow_pos (ha.trans m.1) _) (Real.sin_pos_of_mem_Ioo m.2.1)) (by norm_num)

theorem box_eq (ha : 0<a) : metricEndVolume a a=
    (volume.restrict (regularBox a)).withDensity (fun y => ENNReal.ofReal (boxDensity y)) := by
  have e : ((volume.restrict (Ioi a)).prod angularBase)=volume.restrict (regularBox a) := by
    unfold angularBase polarBase azimuthBase regularBox
    simp only [Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [metricEndVolume,e]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (open_box a).measurableSet] with y m
  exact congrArg ENNReal.ofReal (volume_density ha (coords y) m.1 (Ioo_subset_Icc_self m.2.1))

theorem box_integral (ha : 0<a) (f : EulerShell → ℝ) :
    (∫ y, f y ∂metricEndVolume a a)=∫ y in regularBox a, boxDensity y*f y := by
  have dm : Measurable (fun y => ENNReal.ofReal (boxDensity y)) := by unfold boxDensity; fun_prop
  rw [box_eq ha,integral_withDensity_eq_integral_toReal_smul dm
    (ae_of_all _ (fun y => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (open_box a).measurableSet] with y m
  exact congrArg (fun c : ℝ => c*f y) (ENNReal.toReal_ofReal (box_density_pos ha m).le)

end Ricci5.EguchiHanson.AngularForms.FrameJet
