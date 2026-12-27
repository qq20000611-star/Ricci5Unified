import Ricci5.KummerHorizonJet

/-! # Euclidean normalization of the product stack -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Horizon

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open ProductAtlas BaseMetric Mark Collar
open AtlasHeat Parametrix
variable [FlatShape] {x y : E} {t r a b S T α : ℝ} {q w : C2} {v u : Spin} {j : J} {z : Y}

open Kummer.Residual (Jet Sharp spatial Form)
open HeatGauge (eu)
open Spatial (sharp)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : V → E → Fibre} {c : V} {U : J → Field}


open Kummer.Residual (DualAt)
variable {f f' : E → Fibre}

theorem standard_norm (x : E) : value standard x x = ‖x‖^2 := by
  have l : flatNorm (lateral x) = ‖Outer.off x‖^2 :=
    ((Outside.norm (lateral x) (height x)).symm.trans (by rw [BaseMetric.split]))
  rw [standard,value_stack euclid_symm,euclid_diag,l,height_eq,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ (n:=4)]
  simp only [Real.norm_eq_abs,sq_abs]
  rw [pow_two (x.ofLp 0)]
  rfl

theorem standard_coeff (x y : E) :
    value standard x y = ∑ i, x i * y i := by
  have k := standard_norm (x+y)
  have l : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2 + 2 * ∑ i, x i*y i := by
    simp only [EuclideanSpace.norm_sq_eq,PiLp.add_apply,Real.norm_eq_abs,sq_abs,
      Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [l,←standard_norm,←standard_norm] at k
  have m : value standard (x+y) (x+y) =
      value standard x x + value standard x y + (value standard y x + value standard y y) := by
    simp only [value,map_add,add_apply]
    ring
  rw [m,value_sym standard y x] at k
  linarith

theorem sq_standard : ProductAtlas.sq standard = 1 := by
  ext i j
  change standard (key i j) = _
  rw [←value_e standard,standard_coeff]
  simp [e,Matrix.one_apply,eq_comm]

theorem definite : (ProductAtlas.sq standard).PosDef := sq_standard ▸ Matrix.PosDef.one

end Ricci5.Horizon
