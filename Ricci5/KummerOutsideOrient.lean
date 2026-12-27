import Ricci5.KummerOutsideRead

/-! # Coordinate reflection and equality on equal representatives -/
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

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

theorem reflect_positive (m : 0 < ρ x) : 0 < ρ (reflect x) := by
  rw [ρ, Cover.even]
  exact m

theorem frame_pos (h : 0 < ρ x) (l : 0 < ρ y) (e : foot x = foot y)
    (k : Circle.exp (x 0) = Circle.exp (y 0)) : frame x = frame y := by
  have m := center h (arc_at _).choose_spec
  have n := center l (arc_at _).choose_spec
  rw [m.frame_eq,n.frame_eq]
  exact match_pick m n e k

theorem frame_flip (h : 0 < ρ x) (w : Fibre) (j : J) :
    frame (reflect x) w j = parity j * frame x w j := by
  have m := center (reflect_positive h) (arc_at _).choose_spec
  have n := center h (arc_at _).choose_spec
  have e := project_reflect x
  rw [m.frame_eq,n.frame_eq,←e]
  have a := n.mem
  rw [←e] at a
  have l := reverse m n (foot_reflect x) (by simp [reflectSign])
  rw [←refl_sign,←l,←Site.pick_convert m.mem a,LinearEquiv.symm_apply_apply]

end Ricci5.Outside
