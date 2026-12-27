import Ricci5.EguchiHansonSliceSub

/-! The original pointwise product heat equation. The values need
not be in L² and no equation for a differentiated solution is assumed. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

structure PointHeat (ha : 0<a) (c T : ℝ) where
  val : Profile OpenChart Columns
  time : Profile OpenChart Columns
  axial : Profile OpenChart Columns
  axial₂ : Profile OpenChart Columns
  con : ∀ t≤T, ∀ z, Continuous (val t z)
  ct : ∀ t≤T, ∀ z, Continuous (time t z)
  cz : ∀ t≤T, ∀ z, Continuous (axial t z)
  czz : ∀ t≤T, ∀ z, Continuous (axial₂ t z)
  dt : ∀ t≤T, ∀ z x, HasDerivWithinAt (fun r => val r z x) (time t z x) (Iic T) t
  dz : ∀ t≤T, ∀ z x, HasDerivAt (fun r => val t r x) (axial t z x) z
  dzz : ∀ t≤T, ∀ z x, HasDerivAt (fun r => axial t r x) (axial₂ t z x) z
  slice : ∀ t≤T, ∀ z, HeatSlice ha c (val t z) (time t z) (axial₂ t z)

namespace PointHeat

def sub (u w : PointHeat ha c T) : PointHeat ha c T where
  val t z x := u.val t z x-w.val t z x
  time t z x := u.time t z x-w.time t z x
  axial t z x := u.axial t z x-w.axial t z x
  axial₂ t z x := u.axial₂ t z x-w.axial₂ t z x
  con t ht z := (u.con t ht z).sub (w.con t ht z)
  ct t ht z := (u.ct t ht z).sub (w.ct t ht z)
  cz t ht z := (u.cz t ht z).sub (w.cz t ht z)
  czz t ht z := (u.czz t ht z).sub (w.czz t ht z)
  dt t ht z x := (u.dt t ht z x).sub (w.dt t ht z x)
  dz t ht z x := (u.dz t ht z x).sub (w.dz t ht z x)
  dzz t ht z x := (u.dzz t ht z x).sub (w.dzz t ht z x)
  slice t ht z := (u.slice t ht z).sub (w.slice t ht z)

def back (u : PointHeat ha c T) {h : ℝ} (l : 0≤h) : PointHeat ha c T where
  val t := u.val (t-h)
  time t := u.time (t-h)
  axial t := u.axial (t-h)
  axial₂ t := u.axial₂ (t-h)
  con t ht := u.con (t-h) ((sub_le_self _ l).trans ht)
  ct t ht := u.ct (t-h) ((sub_le_self _ l).trans ht)
  cz t ht := u.cz (t-h) ((sub_le_self _ l).trans ht)
  czz t ht := u.czz (t-h) ((sub_le_self _ l).trans ht)
  dt t ht z x := by
    have d := ((hasDerivAt_id' t).sub_const h).hasDerivWithinAt (s:=Iic T)
    simpa [Function.comp_def] using!
      (u.dt (t-h) ((sub_le_self _ l).trans ht) z x).scomp t d
        (fun _ m => mem_Iic.mpr ((sub_le_self _ l).trans m))
  dz t ht := u.dz (t-h) ((sub_le_self _ l).trans ht)
  dzz t ht := u.dzz (t-h) ((sub_le_self _ l).trans ht)
  slice t ht := u.slice (t-h) ((sub_le_self _ l).trans ht)

def shift (u : PointHeat ha c T) (h : ℝ) : PointHeat ha c T where
  val t z := u.val t (z+h)
  time t z := u.time t (z+h)
  axial t z := u.axial t (z+h)
  axial₂ t z := u.axial₂ t (z+h)
  con t ht z := u.con t ht (z+h)
  ct t ht z := u.ct t ht (z+h)
  cz t ht z := u.cz t ht (z+h)
  czz t ht z := u.czz t ht (z+h)
  dt t ht z := u.dt t ht (z+h)
  dz t ht z x := by
    simpa [Function.comp_def] using!
      (u.dz t ht (z+h) x).scomp z ((hasDerivAt_id' z).add_const h)
  dzz t ht z x := by
    simpa [Function.comp_def] using!
      (u.dzz t ht (z+h) x).scomp z ((hasDerivAt_id' z).add_const h)
  slice t ht z := u.slice t ht (z+h)

def diff (u : PointHeat ha c T) (h : ℝ) := (u.shift h).sub u

end PointHeat

end Ricci5.EguchiHanson.Link
