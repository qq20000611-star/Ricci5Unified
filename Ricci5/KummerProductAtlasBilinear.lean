import Ricci5.KummerProductAtlasCoefficient
import Ricci5.KummerSpatialNatural

/-! # The tensor output of the product Lichnerowicz operator -/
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

def curveForm (g : Jet Space5) (b : Sharp Space5) : Tri Space5 Space5 :=
  let A := christ b g.d
  let D := dc b g
  slot3 y z x => D x y z - D y x z + A x (A y z) - A y (A x z)

def lapForm (g : Jet Space5) (b : Sharp Space5) (l : Jet Space5) : Form Space5 :=
  let R := curveForm g b
  let f := standard 5
  let H := hess (christ b g.d) (dc b g) l
  bundle2 (fun x y => (∑ i, H (f.e i) (b (f.l i)) x y) +
    (∑ i, l.val (R x y (f.e i)) (b (f.l i))) + (∑ i, l.val (R y x (f.e i)) (b (f.l i))) -
    (∑ i, f.l i (R x (b (l.val y)) (f.e i))) - ∑ i, f.l i (R y (b (l.val x)) (f.e i)))
    (by intros; simp only [map_add,_root_.add_apply,Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul,_root_.smul_apply,smul_eq_mul,←Finset.mul_sum]; ring)
    (by intros; simp only [map_add,_root_.add_apply,Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul,_root_.smul_apply,smul_eq_mul,←Finset.mul_sum]; ring)

theorem lap_apply : lapForm g b l x y = lich (standard 5) g b l x y := rfl

theorem lap_sym (s : l.Sym) (x y : Space5) : lapForm g b l x y = lapForm g b l y x := by
  rw [lap_apply,lap_apply,lich,lich]
  have h : rough (standard 5) g b l x y = rough (standard 5) g b l y x :=
    Finset.sum_congr rfl fun _ _ => s.hess_sym _ _ _ _ _ _
  rw [h]; ring

end Ricci5.ProductAtlas
