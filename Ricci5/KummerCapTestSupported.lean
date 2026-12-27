import Ricci5.KummerCapTestStokes

/-! # Integrability by extension to the compact closed radial and angular box -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.CapTest

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

theorem supported (ha : 0 < a) {F G : EulerShell → ℝ} (c : Continuous G)
    (e : ∀ y ∈ regularBox a, F y = G y) (h : ∀ y ∈ regularBox a, r < y.1 → F y = 0) :
    Integrable F (metricEndVolume a a) := by
  let L := Icc a r ×ˢ Link.box
  have l : IsCompact L := isCompact_Icc.prod Link.compact_box
  have d : Continuous boxDensity := by unfold boxDensity; fun_prop
  rw [box_eq ha]
  apply (integrable_withDensity_iff_integrable_smul' d.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).2
  have j := (d.mul c).continuousOn.integrableOn_compact (μ:=volume) l
  apply ((j.integrable_indicator l.measurableSet).restrict (s:=regularBox a)).congr
  filter_upwards [ae_restrict_mem (open_box a).measurableSet] with y m
  simp only [ENNReal.toReal_ofReal (box_density_pos ha m).le,smul_eq_mul]
  by_cases t : r < y.1
  · have n : y ∉ L := fun b => t.not_ge b.1.2
    rw [indicator_of_notMem n,h _ m t,mul_zero]
  have z : y ∈ L := ⟨⟨le_of_lt m.1,le_of_not_gt t⟩,Ioo_subset_Icc_self m.2.1,
    Ioo_subset_Icc_self m.2.2.1,Ioo_subset_Icc_self m.2.2.2⟩
  rw [indicator_of_mem z,e _ m]
  rfl

end Ricci5.CapTest
