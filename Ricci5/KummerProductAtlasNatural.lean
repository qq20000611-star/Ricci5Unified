import Ricci5.KummerProductAtlasCommute

/-! # The tensor heat equation is natural under fixed changes of coordinates -/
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

theorem Transports.jet (h : r.Transports U W)
    (a : ∀ c, Smooth T (U c) (t,u)) (s : ∀ c, Smooth T (W c) (r.map t)) :
    r.change.Pulls (layer W (r.map t)) (layer U (t,u)) := by
  have d : ContDiffAt ℝ 2 (field W t) (conj r.φ (eu.symm u)) := by
    rw [r.base]
    apply field_smooth
    rw [eu.apply_symm_apply]
    exact fun c => (s c).space
  have e : ContDiffAt ℝ 2 (field U t) (eu.symm u) := by
    apply field_smooth
    rw [eu.apply_symm_apply]
    exact fun c => (a c).space
  have k := (h.material t).spatial r.regular d e r.real r.derivative
  rw [r.base] at k
  exact k

theorem Transports.heat_eq (h : r.Transports U W) (p : 0 < T) (m : t ∈ Icc 0 T)
    (a : ∀ c, Smooth T (U c) (t,u)) (s : ∀ c, Smooth T (W c) (r.map t))
    (f : r.change.Pulls (H (r.map t)) (G (t,u))) (n : (G (t,u)).Metric (B (t,u)))
    (k : (H (r.map t)).Metric (D (r.map t))) :
    heat T U G B (t,u) = r.act (heat T W H D (r.map t)) := by
  rw [heat,heat,map_sub,h.time p m s]
  congr 1
  funext c
  change lapForm _ _ _ _ _ = value _ (r.L (e c.val.1)) (r.L (e c.val.2))
  rw [lap_apply,value_lap (layer_sym s),pull_lich f k n (h.jet a s)]
  have e' (j : Ix) : r.change.J (unit j) = eu.symm (r.L (e j)) := by
    rw [←eu_axis]; rfl
  rw [e',e']

end Transition

end Ricci5.ProductAtlas
