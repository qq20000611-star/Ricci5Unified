import Ricci5.KummerUntwistProduct

/-! # The limiting twist is a regular product coordinate change -/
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

theorem forward (q : C2) : ContDiffAt ℝ ∞ (wind P) q :=
  (Twisted.regular (f:=fun _ => P) (A:=id) h contDiffAt_const contDiffAt_id).2

omit [FlatShape] in
theorem inverse (q i : C2) :
    fderiv ℝ (unwind P) (wind P q) (fderiv ℝ (wind P) q i) = i := by
  by_cases k : 0 < P.2
  · rw [show wind P = Mark.go (Twisted.param P) from funext fun i => ite_eq_left k,
      show unwind P = Mark.back (Twisted.param P) from funext fun i => ite_eq_left k]
    exact (Twisted.allowed h k).back_go q i
  rw [show wind P = id from funext fun i => ite_eq_right k,
    show unwind P = id from funext fun i => ite_eq_right k, fderiv_id, fderiv_id]
  rfl

def linear (q : C2) : C2 ≃L[ℝ] C2 :=
  if a : 0 < P.2 then (Twisted.allowed h a).frame q else .refl ℝ _

omit [FlatShape] in
theorem jac (q : C2) :
    (linear h q).toContinuousLinearMap = fderiv ℝ (wind P) q := by
  by_cases k : 0 < P.2
  · rw [linear,dite_eq_left k,show wind P = Mark.go (Twisted.param P) from
      funext fun i => ite_eq_left k]; rfl
  rw [linear,dite_eq_right k,show wind P = id from funext fun i => ite_eq_right k,fderiv_id]; rfl

theorem regular (x : E) : ContDiffAt ℝ ∞ (extend (wind P)) x := smooth (forward h _)

def change (x : E) : Transition x where
  φ := extend (wind P)
  smooth := (regular h _).of_le (by simp)
  L := (flat.symm.trans ((linear h (lateral x)).prodCongr (.refl ℝ ℝ))).trans flat
  jac := by
    rw [differential ((forward h _).differentiableAt (by simp)),←jac h]
    rfl

end Ricci5.Untwist
