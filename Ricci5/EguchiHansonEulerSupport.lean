import Ricci5.CapHeatEndMoments
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The full angular box, including the seams and poles, is in the
support of the end measure. At the bolt no Euler chart is required. -/
noncomputable section
open Set MeasureTheory
namespace Ricci5.EguchiHanson.PeriodForm

def regularBox (R : ℝ) : Set EulerShell :=
  Ioi R ×ˢ Ioo 0 Real.pi ×ˢ Ioo 0 (2*Real.pi) ×ˢ Ioo 0 (2*Real.pi)
def fullBox (R : ℝ) : Set EulerShell :=
  Ioi R ×ˢ Icc 0 Real.pi ×ˢ Icc 0 (2*Real.pi) ×ˢ Icc 0 (2*Real.pi)

theorem ae_regularBox {a R : ℝ} (ha : 0<a) (hR : a≤R) {p : EulerShell → Prop}
    (h : ∀ᵐ y ∂metricEndVolume a a, p y) :
    ∀ᵐ y ∂volume.restrict (regularBox R), p y := by
  have meas : Measurable angularWeight := by unfold angularWeight polarWeight azimuthWeight; fun_prop
  have rad : Measurable radialJacobian := by unfold radialJacobian; fun_prop
  have angle : Measurable (fun y : EulerShell => angularWeight y.2) := meas.comp measurable_snd
  rw [endVolume_eq ha le_rfl,endMeasure,tailBase,angularLaw_density,prod_withDensity_right meas,
    ae_withDensity_iff rad,ae_withDensity_iff angle] at h
  unfold angularBase polarBase azimuthBase at h
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict] at h
  have sub : regularBox R ⊆ Ioi a ×ˢ Ioc 0 Real.pi ×ˢ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi) :=
    fun y hy => ⟨hR.trans_lt hy.1,Ioo_subset_Ioc_self hy.2.1,Ioo_subset_Ioc_self hy.2.2.1,
      Ioo_subset_Ioc_self hy.2.2.2⟩
  have mo := Measure.restrict_mono_set (volume : Measure EulerShell) sub
  have op : IsOpen (regularBox R) := isOpen_Ioi.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  filter_upwards [ae_mono mo h,ae_restrict_mem (μ:=volume) op.measurableSet] with y hy hmem
  have hr : 0<y.1 := (ha.trans_le hR).trans hmem.1
  have ht := Real.sin_pos_of_mem_Ioo hmem.2.1
  apply hy
  · unfold angularWeight polarWeight azimuthWeight
    positivity
  · unfold radialJacobian
    positivity

theorem vanishes_on_fullBox {a R : ℝ} (ha : 0<a) (hR : a≤R)
    {f : EulerShell → ℝ} (hf : ContinuousOn f (fullBox R))
    (ae : ∀ᵐ y ∂metricEndVolume a a, R<y.1 → f y=0) : EqOn f (fun _ => 0) (fullBox R) := by
  have op : IsOpen (regularBox R) := isOpen_Ioi.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  have sub : regularBox R ⊆ fullBox R :=
    fun _ hy => ⟨hy.1,Ioo_subset_Icc_self hy.2.1,Ioo_subset_Icc_self hy.2.2.1,Ioo_subset_Icc_self hy.2.2.2⟩
  have close : fullBox R ⊆ closure (regularBox R) := by
    unfold regularBox
    rw [closure_prod_eq,closure_prod_eq,closure_prod_eq,closure_Ioo Real.pi_pos.ne,
      closure_Ioo (show 0≠2*Real.pi by positivity)]
    exact fun y hy => ⟨subset_closure hy.1,hy.2⟩
  have zero : f =ᵐ[volume.restrict (regularBox R)] fun _ => 0 := by
    filter_upwards [ae_regularBox ha hR ae,ae_restrict_mem (μ:=volume) op.measurableSet] with y h m
    exact h m.1
  exact (Measure.eqOn_open_of_ae_eq zero op (hf.mono sub) continuousOn_const).of_subset_closure
    hf continuousOn_const sub close

end Ricci5.EguchiHanson.PeriodForm
