import Ricci5.KummerUntwistNatural

/-! # The twisted limit becomes a system of independent scalar heat equations -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Untwist

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder
open Twisted (Rotation wind unwind)
open BaseMetric (lateral height)
open Outer (off)
variable [FlatShape] {P : Rotation} {x y : E} {z : Y} {j : J} {r t M T : ℝ} {b : Bool}
  {U W : J → Field} {q : C2} {f : C2 → C2}

variable (h : Mark.Band P.1)
include h

theorem heat (a : 0 < ‖off z.2‖) (d : ∀ j, Classical (U j) (map P z))
    (g : ∀ j, Horizon.eval (point P (map P z)) U j (map P z) = 0) (j : J) :
    Outer.Heated (field P U j) z := by
  let A := fun _ : E => Horizon.standard
  let B := Twisted.shape (P,0,0)
  let r := change h z.2
  have k : 0 < ‖off (r.φ z.2)‖ := by
    change 0 < ‖off (extend (wind P) z.2)‖
    rwa [radius h]
  have u : r.Transports (field P U) U := Eventually.of_forall fun _ _ => rfl
  have v : r.Transports (static A) (static B) := by
    filter_upwards [(off.continuous.norm.continuousAt.eventually (lt_mem_nhds a))]
      with x m t
    exact (pull h m).symm
  apply (carry h d j).heated
  rw [←Horizon.eval_flat,←Horizon.pair_const z.2]
  exact natural (t:=z.1) u v Horizon.definite (positive h k) contDiffAt_const
    (shape h k) (carry h d) d g j

end Ricci5.Untwist
