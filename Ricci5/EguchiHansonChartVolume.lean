import Ricci5.EguchiHansonNormalTensor

/-! Metric volume on the open compactified chart. The arbitrary value
outside the regular box has zero effect on the resulting measure. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}

def centreAngle : OpenChart :=
  ⟨(1/2,Real.pi/2,Real.pi,Real.pi),by
    unfold inside
    simp only [mem_prod,mem_Ioo]
    exact ⟨⟨by norm_num,by norm_num⟩,⟨by positivity,by linarith [Real.pi_pos]⟩,
      ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩,⟨Real.pi_pos,by linarith [Real.pi_pos]⟩⟩⟩

open scoped Classical in
def toOpen (ha : 0<a) (y : EulerShell) : OpenChart :=
  if m : y∈regularBox a then ⟨pull a y,pull_inside ha m⟩ else centreAngle

theorem toOpen_eq (ha : 0<a) {y : EulerShell} (m : y∈regularBox a) :
    (toOpen ha y).val=pull a y := by simp [toOpen,m]

theorem toOpen_meas (ha : 0<a) : Measurable (toOpen ha) := by
  classical
  have m : Measurable (pull a) := by unfold pull shrink; fun_prop
  have e : (fun y => (toOpen ha y).val)=(regularBox a).piecewise (pull a)
      (fun _ => centreAngle.val) := by
    funext y
    by_cases h : y∈regularBox a <;> simp [toOpen,h]
  have h : Measurable (fun y => (toOpen ha y).val) := by
    rw [e]
    exact m.piecewise (open_box a).measurableSet measurable_const
  exact h.subtype_mk

theorem toOpen_cont (ha : 0<a) : ContinuousOn (toOpen ha) (regularBox a) := by
  have c : ContinuousOn (fun y => (toOpen ha y).val) (regularBox a) :=
    (pull_continuous ha).congr (fun _ m => toOpen_eq ha m)
  rw [continuousOn_iff_continuous_restrict]
  exact c.restrict.subtype_mk _

def chartVol (ha : 0<a) := (metricEndVolume a a).map (toOpen ha)

instance chartVol_pos (ha : 0<a) : (chartVol ha).IsOpenPosMeasure where
  open_pos U o n := by
    obtain ⟨x,m⟩ := n
    let y : EulerShell := (radial a x.val.1,x.val.2)
    have g : y∈regularBox a := regular_point ha x.property
    have eq : toOpen ha y=x := by
      apply Subtype.ext
      rw [toOpen_eq ha g]
      simp only [y,pull,shrink_radial ha x.property.1]
    have nz := ((toOpen_cont ha).isOpen_inter_preimage (open_box a) o).measure_ne_zero volume
      ⟨y,g,show toOpen ha y∈U from eq.symm ▸ m⟩
    unfold chartVol
    rw [Measure.map_apply (toOpen_meas ha) o.measurableSet]
    intro bad
    have h : ∀ᵐ p ∂metricEndVolume a a, p∉toOpen ha ⁻¹' U := by
      simpa only [ae_iff,not_not] using! bad
    have v := ae_regularBox ha le_rfl h
    rw [ae_iff] at v
    simp only [not_not,ofPred_mem_eq,Measure.restrict_apply ((toOpen_meas ha) o.measurableSet)] at v
    exact nz ((Set.inter_comm _ _).symm ▸ v)

abbrev Fibre (ha : 0<a) := Lp Columns 2 (chartVol ha)

theorem metric_inner (ha : 0<a) (u v : Fibre ha) :
    ⟪u,v⟫=∫ y, ⟪u (toOpen ha y),v (toOpen ha y)⟫ ∂metricEndVolume a a := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_map (toOpen_meas ha).aemeasurable
    ((Lp.stronglyMeasurable u).inner (Lp.stronglyMeasurable v)).aestronglyMeasurable

end Ricci5.EguchiHanson.Link
