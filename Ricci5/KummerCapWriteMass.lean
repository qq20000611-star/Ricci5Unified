import Ricci5.KummerCapReadCovariance

/-! # The exact cap reinsertion factor has no dependence on the collapse scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapWrite

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.PeriodFrame (magnitude lift)
open Kummer.Residual (Form)
open ALE (Spin radius)
variable {v u w : Spin} {a b s r S : ℝ} {p i j : C2} {d : Bool}

open EguchiHanson.PeriodForm MeasureTheory ALE

theorem mass (h : 0 < a) :
    radialModelMass a (coreCut a) = radialModelMass 1 (coreCut 1) := by
  have t := integral_comp_mul_left_Ioi' (fun r => coreCut a r * radialEnergy a r) 1 h
  rw [mul_one,smul_eq_mul,← integral_const_mul] at t
  rw [radialModelMass,← t,radialModelMass]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have p : 0 < r := zero_lt_one.trans hr
  have c : coreCut a (a*r) = coreCut 1 r := by
    unfold coreCut
    congr 1
    field_simp
  dsimp only
  rw [c,radialEnergy,radialEnergy]
  norm_num
  field_simp

theorem factor (h : 0 < a) : trimFactor a = trimFactor 1 := by
  rw [trimFactor,trimFactor,mass h]

end Ricci5.CapWrite
