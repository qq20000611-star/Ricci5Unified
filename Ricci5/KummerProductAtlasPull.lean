import Ricci5.KummerProductAtlasFibre

/-! # The pullback representation and its composition law -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

abbrev End := E →L[ℝ] E
def assign (L : End) : Fibre →ₗ[ℝ] Fibre where
  toFun h c := value h (L (e c.val.1)) (L (e c.val.2))
  map_add' h k := by
    ext c
    simp [value_sum,add_mul,mul_add,Finset.sum_add_distrib]
  map_smul' r h := by
    ext c
    simp only [value_sum,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem assign_key (L : End) (h : Fibre) (i j : Ix) :
    assign L h (key i j) = value h (L (e i)) (L (e j)) := by
  change value h (L (e (min i j))) (L (e (max i j))) = _
  rcases le_total i j with hij|hji
  · rw [min_eq_left hij,max_eq_right hij]
  · rw [min_eq_right hji,max_eq_left hji,value_sym]

theorem assign_value (L : End) (h : Fibre) (x y : E) :
    value (assign L h) x y = value h (L x) (L y) := by
  rw [value_sum]
  conv => rhs; arg 2; arg 2; rw [← move_full x]
  conv => rhs; arg 3; arg 2; rw [← move_full y]
  simp only [assign_key,value,move,coord,map_sum,map_smul,_root_.sum_apply,
    _root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem assign_comp (L K : End) (h : Fibre) :
    assign (L.comp K) h = assign K (assign L h) := by
  funext c
  exact (assign_value L h (K (e c.val.1)) (K (e c.val.2))).symm

@[simp] theorem assign_id (h : Fibre) : assign (ContinuousLinearMap.id ℝ E) h = h := by
  funext c
  exact (value_e h c.val.1 c.val.2).trans (congrArg h (key_of c))

end Ricci5.ProductAtlas
