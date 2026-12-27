import Ricci5.EguchiHansonPowerEnvelope
import Ricci5.EguchiHansonDomainEquation

/-! Realize the transverse part of the product heat equation directly
from a pointwise equation for the full trace-free tensor. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

def sliceMatrix (ha : 0<a) (f : OpenChart → Columns) (p : Space4) :=
  adaptedEntries (p 3) (f (toOpen ha (euler p)))

theorem represented {v : Fibre ha} {f : OpenChart → Columns} (e : f=ᵐ[chartVol ha] v) :
    ∀ᵐ y ∂metricEndVolume a a, fibreEntries v y=sliceMatrix ha f (coords y) := by
  filter_upwards [ae_of_ae_map (toOpen_meas ha).aemeasurable e] with y hy
  exact congrArg (adaptedEntries y.2.2.2) hy.symm

theorem represented_diff {v w : Fibre ha} {f g : OpenChart → Columns}
    (e : f=ᵐ[chartVol ha] v) (h : g=ᵐ[chartVol ha] w) (c : ℝ) :
    ∀ᵐ y ∂metricEndVolume a a, fibreEntries (v-c • w) y=
      sliceMatrix ha (fun x => f x-c • g x) (coords y) := by
  apply represented
  filter_upwards [e,h,Lp.coeFn_sub v (c • w),Lp.coeFn_smul c w] with x eq r t s
  rw [eq,r,t,Pi.sub_apply,s]
  rfl

structure HeatSlice (ha : 0<a) (c : ℝ) (f d b : OpenChart → Columns) where
  normal : NormalTensor a (sliceMatrix ha f)
  symmetric : ∀ y∈regularBox a, (sliceMatrix ha f (coords y))ᵀ=sliceMatrix ha f (coords y)
  trace : ∀ y∈regularBox a, Matrix.trace (sliceMatrix ha f (coords y))=0
  equation : ∀ y∈regularBox a, tensorLichnerowicz a (sliceMatrix ha f) (coords y)=
    sliceMatrix ha (fun x => d x-c • b x) (coords y)

theorem HeatSlice.graph {f d b : OpenChart → Columns} (s : HeatSlice ha c f d b)
    {u v w : Fibre ha} (p : f=ᵐ[chartVol ha] u) (q : d=ᵐ[chartVol ha] v)
    (r : b=ᵐ[chartVol ha] w) :
    FibreGraph u (v-c • w) (projected (sliceMatrix ha f)) := by
  refine graph_of_equation s.normal s.symmetric s.trace (represented p) ?_
  filter_upwards [represented_diff q r c,ae_box ha] with y e m
  exact e.trans (s.equation y m).symm

end Ricci5.EguchiHanson.Link
