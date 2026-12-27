import Ricci5.EguchiHansonHeatGraph

/-! Differences of actual trace-free tensor solutions on the same
transverse manifold, including the regularity at the exceptional sphere. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}


theorem sliceMatrix_sub (ha : 0<a) (f g : OpenChart → Columns) (p : Space4) :
    sliceMatrix ha (fun x => f x-g x) p=sliceMatrix ha f p-sliceMatrix ha g p := by
  simp only [sliceMatrix,adaptedEntries,entries_sub,Matrix.mul_sub,Matrix.sub_mul]

theorem slice_combine (ha : 0<a) (f g : OpenChart → Columns) :
    sliceMatrix ha (fun x => f x-g x)=combine 1 (-1) (sliceMatrix ha f) (sliceMatrix ha g) := by
  funext y
  rw [sliceMatrix_sub]
  simp only [combine,one_smul,neg_smul,sub_eq_add_neg,Pi.add_apply,Pi.neg_apply]

def HeatSlice.sub {f d b F D B : OpenChart → Columns}
    (p : HeatSlice ha c f d b) (q : HeatSlice ha c F D B) :
    HeatSlice ha c (fun x => f x-F x) (fun x => d x-D x) (fun x => b x-B x) where
  normal := by
    rw [slice_combine]
    exact p.normal.lin q.normal 1 (-1)
  symmetric y m := by rw [sliceMatrix_sub,Matrix.transpose_sub,p.symmetric y m,q.symmetric y m]
  trace y m := by rw [sliceMatrix_sub,Matrix.trace_sub,p.trace y m,q.trace y m,sub_zero]
  equation y m := by
    have e : (fun x => d x-D x-c • (b x-B x)) =
        (fun x => (d x-c • b x)-(D x-c • B x)) := by
      funext x
      rw [smul_sub]
      abel
    rw [slice_combine,lich_combine ha (coords_chart m) 1 (-1)
      (p.normal.tensor.c2 m) (q.normal.tensor.c2 m),e,sliceMatrix_sub,
      p.equation y m,q.equation y m,one_smul,neg_smul,one_smul,sub_eq_add_neg]

end Ricci5.EguchiHanson.Link
