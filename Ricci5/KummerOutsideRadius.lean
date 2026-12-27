import Ricci5.KummerOutsideCover

/-! # Equality of the analytic singular locus with the exceptional orbits -/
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

abbrev ρ (x : E) := Outer.physical.radius.ρ x

theorem foot_axis (s : ℝ) : foot (axisPt s) = 0 := by
  have e : tail (axisPt s) = 0 := by ext i; simp [axisPt,e]
  rw [foot,e,wrap_origin_eq]

theorem zero (x : E) : ρ x = 0 ↔ - foot x = foot x := by
  rw [ρ, Cover.zero_iff]
  constructor
  · rintro ⟨v,m,s,rfl⟩
    rw [foot_add,foot_axis,zero_add]
    apply ((period _).mp _).2
    rw [← Outer.cell_periods Outer.aligned]
    exact m
  intro e
  refine ⟨x-axisPt (x 0),?_,x 0,by abel⟩
  change x-axisPt (x 0) ∈ (Outer.cell Outer.aligned).Λ
  have m : x-axisPt (x 0) ∈ Outer.periods Outer.angles := by
    rw [period,foot_sub,foot_axis,sub_zero]
    refine ⟨⟨0,?_⟩,e⟩
    simp [axisPt,AxisHeat.e]
  rwa [← Outer.cell_periods Outer.aligned] at m

theorem positive (x : E) : 0 < ρ x ↔ quotientPoint (foot x) ∈ Kummer.regular := by
  rw [regular,ne_eq,←zero]
  exact ⟨ne_of_gt,lt_of_le_of_ne (Outer.physical.radius.nn _) ∘ Ne.symm⟩

theorem equivalent : x-y ∈ Outer.periods Outer.angles ↔
    Circle.exp (x 0) = Circle.exp (y 0) ∧ -(foot x - foot y) = foot x - foot y := by
  rw [period,foot_sub,Circle.exp_eq_exp]
  apply and_congr_left
  intro _
  exact exists_congr fun i => by change x 0-y 0 = _ ↔ _; constructor <;> intro <;> linarith

omit [FlatShape] in
theorem fixed (b : Tip) : -halfPeriod b = halfPeriod b := neg_halfPeriod b

theorem same (e : Circle.exp (x 0) = Circle.exp (y 0)) (m : foot x = foot y) :
    x-y ∈ Outer.periods Outer.angles := equivalent.mpr ⟨e,by rw [m,sub_self,neg_zero]⟩

theorem translated (e : Circle.exp (x 0) = Circle.exp (y 0)) (m : foot x = halfPeriod b + foot y) :
    x-y ∈ Outer.periods Outer.angles :=
  equivalent.mpr ⟨e,by rw [m,add_sub_cancel_right,fixed]⟩

end Ricci5.Outside
