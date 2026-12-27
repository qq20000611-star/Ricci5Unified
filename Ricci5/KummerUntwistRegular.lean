import Ricci5.KummerUntwistField

/-! # Space-time regularity of the pulled-back components -/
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

theorem jet (x : E) : ContDiffAt ℝ ∞ (jacobian P) x :=
  (regular h x).fderiv_right (by simp)

theorem carry (u : ∀ j, Classical (U j) (map P z)) (j : J) :
    Classical (field P U j) z := by
  have d := smooth_assign (jacobian P z.2) (live U (map P z)) j
  constructor
  · have a : ContDiffAt ℝ 2 (fun x => live U (z.1,extend (wind P) x)) z.2 :=
      contDiffAt_pi.mpr fun i => (u i).space.comp z.2
        (f:=extend (wind P)) ((regular h _).of_le (by simp))
    exact (d.of_le (by simp : 2 ≤ (∞:WithTop ℕ∞))).comp z.2
      (f:=fun x => (jacobian P x,live U (z.1,extend (wind P) x)))
      (((jet h _).of_le (by simp)).prodMk a)
  have a : DifferentiableAt ℝ (fun t => live U (t,extend (wind P) z.2)) z.1 :=
    differentiableAt_pi.mpr fun i => (u i).time
  exact (d.differentiableAt (by simp)).comp z.1
    ((differentiableAt_const (jacobian P z.2)).prodMk a)

theorem positive (a : 0 < ‖off x‖) : (ProductAtlas.sq (Twisted.shape (P,0,0) x)).PosDef :=
  Twisted.definite (q:=0) h (by rw [zero_add,radial]; positivity) P.2 0

theorem shape (a : 0 < ‖off x‖) :
    ContDiffAt ℝ ∞ (Twisted.shape (P,0,0)) x :=
  (Twisted.regular_shape (q:=0) (x:=x) h (by rw [zero_add,radial]; positivity) P.2 0).comp x
    (f:=fun y => ((P,0,0),y)) (by fun_prop)

end Ricci5.Untwist
