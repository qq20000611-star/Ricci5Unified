import Ricci5.EguchiHansonLinkStar
import Ricci5.EguchiHansonEulerSupport

/-! The radial compactification has a continuous inverse at every point
of the regular Euler chart. Its image is dense up to the polar faces. -/
noncomputable section
open Set MeasureTheory
namespace Ricci5.EguchiHanson.Link
open PeriodForm

def shrink (a r : ℝ) := Real.sqrt (1-Real.sqrt (a/r))
def pull (a : ℝ) (y : EulerShell) : ℝ × Angle := (shrink a y.1,y.2)

theorem shrink_radial {a s : ℝ} (ha : 0<a) (hs : s∈Ioo (0:ℝ) 1) :
    shrink a (radial a s)=s := by
  have p : 0<1-s^2 := by nlinarith [hs.1,hs.2]
  have e : a/radial a s=(1-s^2)^2 := by unfold radial; field_simp
  rw [shrink,e,Real.sqrt_sq p.le,sub_sub_cancel,Real.sqrt_sq hs.1.le]

theorem shrink_range {a r : ℝ} (ha : 0<a) (hr : a<r) :
    shrink a r∈Ioo (0:ℝ) 1 := by
  have hp := ha.trans hr
  have lo : 0<Real.sqrt (a/r) := by positivity
  have hi : Real.sqrt (a/r)<1 := by
    simpa using Real.sqrt_lt_sqrt (by positivity) ((div_lt_one hp).mpr hr)
  constructor
  · exact Real.sqrt_pos.mpr (sub_pos.mpr hi)
  · simpa [shrink] using Real.sqrt_lt_sqrt (sub_pos.mpr hi).le (sub_lt_self (1:ℝ) lo)

theorem radial_shrink {a r : ℝ} (ha : 0<a) (hr : a<r) :
    radial a (shrink a r)=r := by
  have hp := ha.trans hr
  have hi : Real.sqrt (a/r)<1 := by simpa using Real.sqrt_lt_sqrt (by positivity) ((div_lt_one hp).mpr hr)
  rw [radial,shrink,Real.sq_sqrt (sub_nonneg.mpr hi.le),sub_sub_cancel,Real.sq_sqrt (by positivity)]
  field_simp

theorem pull_inside {a : ℝ} (ha : 0<a) {y : EulerShell} (hy : y∈regularBox a) :
    pull a y∈inside := ⟨shrink_range ha hy.1,hy.2⟩

theorem pull_continuous {a : ℝ} (ha : 0<a) : ContinuousOn (pull a) (regularBox a) := by
  intro y m
  have n : y.1≠0 := (ha.trans m.1).ne'
  apply ContinuousAt.continuousWithinAt
  unfold pull shrink
  fun_prop (disch:=assumption)

abbrev middle := Ioo (0:ℝ) 1 ×ˢ box

theorem closed_transfer {a : ℝ} (ha : 0<a) {f : ℝ × Angle → ℝ}
    (cf : ContinuousOn f middle)
    (ae : ∀ᵐ y ∂metricEndVolume a a, y∈regularBox a → f (pull a y)=0) :
    EqOn f (fun _ => 0) middle := by
  have sub : inside⊆middle := fun x m => ⟨m.1,(inside_strip m).2⟩
  have c : ContinuousOn (f ∘ pull a) (regularBox a) :=
    cf.comp (pull_continuous ha) (fun _ m => sub (pull_inside ha m))
  have op : IsOpen (regularBox a) := isOpen_Ioi.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
  have zero : f ∘ pull a =ᵐ[volume.restrict (regularBox a)] fun _ => 0 := by
    filter_upwards [ae_regularBox ha le_rfl ae,ae_restrict_mem (μ:=volume) op.measurableSet] with y h m
    exact h m
  have reg := Measure.eqOn_open_of_ae_eq zero op c continuousOn_const
  have d : middle ⊆ closure inside := by
    rw [dense_inside]
    exact fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2⟩
  refine Set.EqOn.of_subset_closure ?_ cf continuousOn_const sub d
  intro x hx
  have m : (radial a x.1,x.2)∈regularBox a := ⟨radial_gt ha hx.1,hx.2⟩
  simpa only [Function.comp_apply,pull,shrink_radial ha hx.1] using reg m

end Ricci5.EguchiHanson.Link
