import Ricci5.KummerEulerSmooth
import Ricci5.EguchiHansonLinkForms

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Restrict a differentiable one-form in four Euler variables to a fixed-radius slice. The cyclic exterior derivative agrees componentwise. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms RealCoordinates Forms
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


def coords (r : ℝ) (z : Link.Angle) : Space4 := ![r,z.1,z.2.1,z.2.2]
def axis (i : Fin 4) : Space4 := Pi.single i 1

def sliceForm (α : One Space4 ℝ) (r : ℝ) : Link.Form :=
  fun i z => α (coords r z) (axis i.succ)

theorem line_value {α : One Space4 ℝ} {x : Space4} (h : DifferentiableAt ℝ α x)
    {f : ℝ → Space4} {t : ℝ} {v : Space4} (d : HasDerivAt f v t)
    (e : x = f t) (w : Space4) :
    deriv (fun s => α (f s) w) t = fderiv ℝ α x v w := by
  have hh := h.hasFDerivAt.comp_hasDerivAt_of_eq t d e
  simpa only [map_zero,add_zero,Function.comp_apply] using! (hh.clm_apply (hasDerivAt_const t w)).deriv

theorem slice_dx {α : One Space4 ℝ} {r : ℝ} {z : Link.Angle}
    (h : DifferentiableAt ℝ α (coords r z)) (i : Fin 3) :
    Link.dx (sliceForm α r i) z = fderiv ℝ α (coords r z) (axis 1) (axis i.succ) := by
  apply line_value h (f := fun s => coords r (s,z.2)) _ rfl
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j <;> simp [coords,axis] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _

theorem slice_dy {α : One Space4 ℝ} {r : ℝ} {z : Link.Angle}
    (h : DifferentiableAt ℝ α (coords r z)) (i : Fin 3) :
    Link.dy (sliceForm α r i) z = fderiv ℝ α (coords r z) (axis 2) (axis i.succ) := by
  apply line_value h (f := fun s => coords r (z.1,s,z.2.2)) _ rfl
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j <;> simp [coords,axis] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _

theorem slice_dz {α : One Space4 ℝ} {r : ℝ} {z : Link.Angle}
    (h : DifferentiableAt ℝ α (coords r z)) (i : Fin 3) :
    Link.dz (sliceForm α r i) z = fderiv ℝ α (coords r z) (axis 3) (axis i.succ) := by
  apply line_value h (f := fun s => coords r (z.1,z.2.1,s)) _ rfl
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j <;> simp [coords,axis] <;> first | exact hasDerivAt_id' _ | exact hasDerivAt_const _ _

theorem slice_wedge {α : One Space4 ℝ} {r : ℝ} {z : Link.Angle}
    (h : DifferentiableAt ℝ α (coords r z)) :
    let u := sliceForm α r
    let x := coords r z
    Link.dot u (Link.exterior u) z =
      α x (axis 1) * dOne α x ![axis 2,axis 3] -
      α x (axis 2) * dOne α x ![axis 1,axis 3] +
      α x (axis 3) * dOne α x ![axis 1,axis 2] := by
  dsimp only
  change sliceForm α r 0 z * (Link.dy (sliceForm α r 2) z-Link.dz (sliceForm α r 1) z) +
    sliceForm α r 1 z * (Link.dz (sliceForm α r 0) z-Link.dx (sliceForm α r 2) z) +
    sliceForm α r 2 z * (Link.dx (sliceForm α r 1) z-Link.dy (sliceForm α r 0) z) = _
  simp only [slice_dx h,slice_dy h,slice_dz h,dOne_apply h]
  simp [sliceForm]
  ring


end Ricci5.Kummer.EHBolt
