import Ricci5.EguchiHansonRawTraces
import Ricci5.EguchiHansonLinkBox
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Integrability of the bolt coordinate Jacobian, without imposing a
positive distance from the exceptional sphere. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a S : ℝ}

def normalR (a s : ℝ) := a+s^2
def normalS (a r : ℝ) := Real.sqrt (r-a)
def normalWeight (a r : ℝ) := (2*normalS a r)⁻¹

theorem normalR_derivative (a s : ℝ) : HasDerivAt (normalR a) (2*s) s := by
  unfold normalR
  simpa using (((hasDerivAt_id' s).pow 2).const_add a)

theorem normalS_pos {r : ℝ} (m : a<r) : 0<normalS a r := Real.sqrt_pos.mpr (sub_pos.mpr m)

theorem normalS_R {s : ℝ} (m : 0≤s) : normalS a (normalR a s)=s := by
  simp [normalS,normalR,Real.sqrt_sq m]

theorem normalR_S {r : ℝ} (m : a≤r) : normalR a (normalS a r)=r := by
  rw [normalR,normalS,Real.sq_sqrt (sub_nonneg.mpr m)]
  ring

theorem radius_image (a : ℝ) (s : 0<S) :
    normalR a '' Ioo 0 S=Ioo a (normalR a S) := by
  ext r
  constructor
  · rintro ⟨t,⟨ht,hS⟩,rfl⟩
    unfold normalR
    exact ⟨by nlinarith,by nlinarith⟩
  · rintro ⟨m,n⟩
    have z := normalR_S m.le
    refine ⟨normalS a r,⟨normalS_pos m,?_⟩,z⟩
    unfold normalR at z n
    nlinarith

theorem weight_integrable (a : ℝ) (s : 0<S) : IntegrableOn (normalWeight a) (Ioo a (normalR a S)) := by
  have d (x) (_ : x∈Ioo 0 S) := (normalR_derivative a x).hasDerivWithinAt (s:=Ioo 0 S)
  have inj : InjOn (normalR a) (Ioo 0 S) := by
    intro x hx y hy e
    exact (normalS_R (a:=a) hx.1.le).symm.trans ((congrArg (normalS a) e).trans (normalS_R hy.1.le))
  rw [←radius_image a s,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo d inj]
  have hc : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 S) :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine hc.congr_fun ?_ measurableSet_Ioo
  intro t m
  have pt : 0<t := m.1
  change 1=|2*t| * (2*normalS a (normalR a t))⁻¹
  rw [normalS_R pt.le,abs_of_pos (by positivity : 0<2*t),mul_inv_cancel₀ (by positivity)]

def boltLayer (a S : ℝ) := Ioo a (normalR a S) ×ˢ OpenAngles

theorem layer_integrable (a : ℝ) (s : 0<S) :
    IntegrableOn (fun y : EulerShell => normalWeight a y.1) (boltLayer a S) := by
  letI : IsFiniteMeasure (volume.restrict Link.box) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact Link.compact_box.measure_lt_top⟩
  have h : IntegrableOn (fun y : EulerShell => normalWeight a y.1)
      (Ioo a (normalR a S) ×ˢ Link.box) := by
    rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict]
    exact (weight_integrable a s).integrable.comp_fst _
  exact h.mono_set (fun y m => ⟨m.1,Ioo_subset_Icc_self m.2.1,Ioo_subset_Icc_self m.2.2.1,
    Ioo_subset_Icc_self m.2.2.2⟩)

end Ricci5.EguchiHanson.AngularForms.FrameJet
