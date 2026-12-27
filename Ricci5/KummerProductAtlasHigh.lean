import Ricci5.KummerProductAtlasSample

/-! # The scalar second order principal symbol of transverse tensor heat -/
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

def gLap (g : Jet Space5) (b : Sharp Space5) (x y : Space5) : Jet Space5 →ₗ[ℝ] ℝ where
  toFun h := lich (standard 5) g b h x y
  map_add' h l := lich_add h l _ _ _ _ _
  map_smul' r h := lich_scale r h _ _ _ _ _

theorem high_eq (g l : Jet Space5) (b : Sharp Space5) (x y : Space5) :
    gLap g b x y (high l) =
      ∑ i, l.dd (unit i) (b ((standard 5).l i)) x y := by
  change lich (standard 5) g b (high l) x y = _
  simp [lich,rough,rmAct,high,Jet.val,Jet.d,hess_apply,gradD_apply,Kummer.Residual.grad_apply,ricci,
    Kummer.Residual.Frame.tr,riem,curve_apply,Jet.dd,standard]

theorem high_sum (g l : Jet Space5) (b : Sharp Space5) (x y : Space5) :
    gLap g b x y (high l) =
      ∑ i, ∑ j, b ((standard 5).l i) j * l.dd (unit i) (unit j) x y := by
  rw [high_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv => lhs; arg 1; arg 1; arg 2; rw [←expand (b _)]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]

end Ricci5.ProductAtlas
