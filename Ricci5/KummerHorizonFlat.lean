import Ricci5.KummerHorizonStandard
import Ricci5.KummerHorizonTransfer
import Ricci5.KummerB4Regular

/-! # The coefficients of the unmarked Euclidean limit -/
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

open Kummer.Residual (lich flatLap flat_lichnerowicz)
open Spatial (unit)
abbrev State := Jet Space5 × Sharp Space5

def frozen : State := (Jet.const (build standard),sharp 1)
def euclidean := coefficients (fun _ => frozen.1) (fun _ => frozen.2)

theorem pair_const (x : E) : pair (fun _ => standard) x = frozen := by
  have i : (build standard).inverse = sharp 1 := by
    rw [(show (build standard).inverse = sharp (ProductAtlas.sq standard) from
      (Spatial.dual definite).inverse),sq_standard]
  simp [pair,jet,spatial,show tensor (fun _ => standard) = (fun _ => build standard) from rfl,
    i,frozen,Jet.const]

omit [FlatShape] in
theorem flat_unit (i : Ix) : sharp 1 ((Spatial.standard 5).l i) = unit i := by
  ext j
  rw [Spatial.sharp_apply]
  simp [Matrix.one_apply,Spatial.standard,unit,Pi.single_apply,eq_comm]

theorem flat_A (i j : Ix) (z : Y) :
    euclidean.A i j z = if i = j then 1 else 0 := by
  change sharp 1 ((Spatial.standard 5).l i) j = _
  rw [flat_unit]
  simp [unit,Pi.single_apply,eq_comm]

theorem flat_B (c d : J) (i : Ix) (z : Y) : euclidean.B c d i z = 0 := by
  change lich (Spatial.standard 5) (Jet.const _) _ (testB d i) _ _ = _
  rw [flat_lichnerowicz]
  simp [flatLap,testB,Jet.dd]

theorem flat_D (c d : J) (z : Y) : euclidean.D c d z = 0 := by
  change lich (Spatial.standard 5) (Jet.const _) _ (testD d) _ _ = _
  rw [flat_lichnerowicz]
  simp [flatLap,testD,Jet.dd,Jet.const]

end Ricci5.Horizon
