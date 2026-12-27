import Ricci5.KummerTrackingFactors

/-! # Hölder and convergence estimates for all coefficients of a varying Lichnerowicz operator -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Tracking

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T S α r s : ℝ} {z y : Y} {f g : I → Field}
variable {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F F' : I → Y → V} {G : I → Y → W} {v v' : V} {w : W} {u : V → W}

open Horizon (State)
open ProductAtlas
open Kummer.Residual (Jet lich)
open Spatial (unit)

def law (F : Y → State) := coefficients (fun y => (F y).1) (fun y => (F y).2)

variable {P : I → Y → State} {Q : Y → State}
variable (a : Track l T α P z (Q z))
include a

theorem symbol (i j : Ix) :
    Track l T α (fun n => (law (P n)).A i j) z ((law Q).A i j z) := by
  let f (d : State) := d.2 ((Spatial.standard 5).l i) j
  have e : ContDiff ℝ 1 f := by unfold f; fun_prop
  exact a.comp e.contDiffAt

theorem lower (j : J) (b : Jet Space5) :
    Track l T α (fun n y => row (P n y).1 (P n y).2 j b) z (row (Q z).1 (Q z).2 j b) := by
  let f (d : State) := lich (Spatial.standard 5) d.1 d.2 b (unit j.val.1) (unit j.val.2)
  have e : ContDiff ℝ 1 f := by unfold f; fun_prop
  exact a.comp e.contDiffAt

theorem control : OperatorBound l T α (fun n => law (P n)) z :=
  ⟨fun i j => (symbol a i j).control,fun c d i => (lower a c (testB d i)).control,
    fun c d => (lower a c (testD d)).control⟩

theorem convergence : OperatorLimit l T (fun n => law (P n)) (law Q) z :=
  ⟨fun i j => (symbol a i j).limit,fun c d i => (lower a c (testB d i)).limit,
    fun c d => (lower a c (testD d)).limit⟩

end Ricci5.Tracking
