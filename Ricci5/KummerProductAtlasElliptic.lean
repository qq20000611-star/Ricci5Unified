import Ricci5.KummerProductAtlasCoefficient

/-! # Pointwise positivity of the principal symbol in any product chart -/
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

variable {G : Geometry} {B : Raises}
open Kummer.AxisChart (mat form_eq)

theorem elliptic (m : (G z).Metric (B z)) : Positive (mat (coefficients G B).A z) := by
  refine ⟨fun i j => m.dual ((standard 5).l j) ((standard 5).l i),?_⟩
  intro v p
  let f := ∑ i, v i • (standard 5).l i
  have a : B z f ≠ 0 := by
    intro h
    have l := m.right f
    rw [h,map_zero] at l
    apply p
    funext k
    have e := DFunLike.congr_fun l (unit k)
    simp [f,standard,_root_.sum_apply,unit,Pi.single_apply] at e
    exact e.symm
  have d := m.positive _ a
  rw [m.right] at d
  refine lt_of_lt_of_eq d ?_
  rw [form_eq]
  simp only [f,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (v j)]
  rfl

end Ricci5.ProductAtlas
