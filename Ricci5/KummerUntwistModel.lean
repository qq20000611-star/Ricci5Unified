import Ricci5.KummerUntwistReturn

/-! # Exclusion of flat and twisted neck limits with either past endpoint -/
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

structure Model (P : Rotation) (b : Bool) (T M : ℝ) (U : J → Field) : Prop where
  band : Mark.Band P.1
  nn : 0 ≤ M
  bound : ∀ z ∈ Pipe.area b T, ∀ j, |U j z| ≤ M/‖off z.2‖
  cont : ∀ j, ContinuousOn (U j) (Pipe.area b T)
  regular : ∀ z ∈ Pipe.inside b T, ∀ j, Classical (U j) z
  equation : ∀ z ∈ Pipe.inside b T, ∀ j, Horizon.eval (point P z) U j z = 0
  start : b = true → ∀ x, 0 < ‖off x‖ → ∀ j, U j (0,x) = 0

theorem Model.zero (d : Model P b T M U) (m : z ∈ Pipe.area b T) (j : J) : U j z = 0 := by
  apply return_zero d.band m _ j
  intro i y k
  obtain ⟨C,q,v⟩ := growth d.band d.nn d.bound i
  refine Pipe.Limit.zero (M:=C) ⟨q,v,continuity d.band d.cont i,?_,?_⟩ k
  · intro x u
    have p := interior d.band u
    exact heat d.band u.2.2 (d.regular _ p) (d.equation _ p) i
  intro e x a
  have w : 0 < ‖off (extend (wind P) x)‖ := (radius d.band x).symm ▸ a
  have b : live U (map P (0,x)) = 0 := funext (d.start e _ w)
  rw [field,b,map_zero]
  rfl

end Ricci5.Untwist
