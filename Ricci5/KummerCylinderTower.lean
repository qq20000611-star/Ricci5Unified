import Ricci5.KummerUpgradeDifference

/-! # Canonical parabolic jet of a function smooth on a closed time interval -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

def tower (T : ℝ) (F : Field) : Tower
  | [] => F
  | [none] => rate T F
  | [some i] => ds i F
  | [some i,some j] => ds i (ds j F)
  | _ => 0

def heat (T : ℝ) (F : Field) (z : Y) := rate T F z - ∑ i, ds i (ds i F) z

theorem tower_eq (T : ℝ) (F : Field) : P (tower T F) = heat T F := rfl

theorem word_one (h : degree w ≤ 1) : w = [] ∨ ∃ i, w = [some i] := by
  cases w with
  | nil => exact Or.inl rfl
  | cons i w =>
    cases i with
    | none => simp [cost] at h; omega
    | some i =>
      cases w with
      | nil => exact .inr ⟨_,rfl⟩
      | cons j w => cases j <;> simp [cost] at h

theorem word_zero (h : degree w = 0) : w = [] := by
  rcases word_one (w:=w) (by omega) with m|⟨i,rfl⟩
  · exact m
  simp [cost] at h

theorem derivatives (a : ∀ z ∈ slab T, Smooth T F z) : Jets (Icc 0 T) (tower T F) 2 := by
  constructor
  · intro w q i t j x
    have m := (a (t,x) j).space
    rcases word_one (w:=w) (by omega) with rfl|⟨h,rfl⟩
    · exact spatial_direction (show SpatialAt F (t,x) from m.differentiableAt (by simp)) i
    exact spatial_direction (show SpatialAt (ds h F) (t,x) from dx_diff m _) i
  intro w q x t j
  obtain rfl := word_zero (w:=w) (by omega)
  exact (a (t,x) j).time.hasDerivWithinAt

theorem trial_heat (a : Trial T F) : Heat T (tower T F) (extend T (heat T F)) := by
  refine ⟨⟨derivatives a.smooth,a.initial,?_⟩,a.cont,a.bounded⟩
  intro z m
  rw [tower_eq,ext_eq _ m]

end Ricci5.Cylinder
