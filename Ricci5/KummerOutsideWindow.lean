import Ricci5.KummerOutsideRadius
import Ricci5.KummerBaseMetricRegular

/-! # Lifting regular points of the resolution to the unwrapped product -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p q : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold}

def project (x : E) : FiveManifold := (Kummer.lift Hopf.north (quotientPoint (foot x)),Circle.exp (x 0))

theorem project_reflect (x : E) : project (reflect x) = project x := by
  have h : quotientPoint (-foot x) = quotientPoint (foot x) := Quotient.sound (Or.inr rfl)
  rw [project,foot_reflect,h,project]
  simp [reflectSign]

theorem project_eq (e : foot x = foot y) (d : Circle.exp (x 0) = Circle.exp (y 0)) :
    project x = project y := by rw [project,project,e,d]

theorem project_onto (P : FiveManifold) (m : blowdown P.1 ∈ Kummer.regular) :
    ∃ x : E, 0 < ρ x ∧ project x = P := by
  obtain ⟨p,w⟩ := Quotient.exists_rep (blowdown P.1)
  obtain ⟨z,q⟩ := wrap_surjective p
  let x := ProductLattice.join (P.2:ℂ).arg z
  have t : quotientPoint (foot x) = blowdown P.1 := by
    simp only [foot,x,ProductLattice.tail_join,q]
    exact w
  refine ⟨x,(positive x).mpr (by rwa [t]),?_⟩
  apply Prod.ext
  · change lift Hopf.north (quotientPoint (foot x)) = _
    rw [t,lift_regular_inverse _ m]
  · change Circle.exp (x 0) = _
    rw [show x 0 = (P.2:ℂ).arg from ProductLattice.join_zero _ _,Circle.exp_arg]

structure Reads (A : Site) (u x : E) : Prop where
  window : ∃ p, A.index = .window p ∧ foot x = p + foot u
  openSet : u ∈ A.chart.target
  angle : Circle.exp (x 0) = Circle.exp (u 0)

def window (m : quotientPoint p ∈ Kummer.regular) (c : Arc) : Site :=
  ⟨.window p,⟨⟨0,window_origin m⟩⟩,c⟩

theorem center (m : 0 < ρ x) {c : Arc} (h : x 0 ∈ c.map.target) :
    Reads (window ((positive _).mp m) c) (axisPt (x 0)) x := by
  have e : axisPt (x 0) = flat (0,x 0) := by
    ext i; fin_cases i <;> simp [axisPt,AxisHeat.e]; all_goals rfl
  refine ⟨⟨foot x,rfl,by rw [foot_axis,add_zero]⟩,?_,by simp [axisPt,AxisHeat.e]⟩
  rw [Site.target,e,flat.symm_apply_apply,Site.domain]
  exact ⟨window_origin ((positive _).mp m),h⟩

end Ricci5.Outside
