import Ricci5.KummerProductAtlasTransform

/-! # Commutation of the spatial and temporal jets with chart changes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j k : Ix} {c d : J}

namespace Transition
variable {u : E} {r : Transition u} {G H : Geometry} {B D : Raises}

theorem Transports.time (h : r.Transports U W) (p : 0 < T) (m : t ∈ Icc 0 T)
    (s : ∀ c, Smooth T (W c) (r.map t)) :
    timeRate T U (t,u) = r.act (timeRate T W (r.map t)) := by
  have a : HasDerivWithinAt (fun s => live W (r.map s)) (timeRate T W (r.map t))
      (Icc 0 T) t := hasDerivWithinAt_pi.mpr fun c => (s c).time.hasDerivWithinAt
  let A := r.act.toContinuousLinearMap
  have e : A ∘ (fun s => live W (r.map s)) = fun s => live U (s,u) := by
    funext s
    exact ((h.self_of_nhds s).trans (by rw [←r.jac]; rfl)).symm
  have d := A.hasFDerivAt.comp_hasDerivWithinAt t a
  rw [e] at d
  exact funext fun c => (hasDerivWithinAt_pi.mp d c).derivWithin (uniqueDiffOn_Icc p _ m)

theorem Transports.material (h : r.Transports U W) (t : ℝ) :
    Pullback (conj r.φ) (field W t) (field U t) (eu.symm u) := by
  have d : Tendsto eu (𝓝 (eu.symm u)) (𝓝 u) := by
    simpa using eu.continuousAt (x:=eu.symm u) |>.tendsto
  filter_upwards [d.eventually h,d.eventually (r.smooth.eventually (by norm_num))]
    with y a k x w
  simp only [field,a]
  have j : eu (conj r.φ y) = r.φ (eu y) := eu.apply_symm_apply _
  rw [j]
  rw [conjugate (k.differentiableAt (by norm_num)),conjugate (k.differentiableAt (by norm_num))]
  simpa only [value,eu.symm_apply_apply] using! assign_value (fderiv ℝ r.φ (eu y))
    (live W (t,r.φ (eu y))) (eu x) (eu w)

end Transition

end Ricci5.ProductAtlas
