import Ricci5.KummerHorizonPolar

/-! # A quadratic numerator in the period vector, free of angular singularities -/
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

open Kummer.Forms
open scoped Quaternion InnerProductSpace

def square (v : Spin) := (v 0)^2 + (v 1)^2 + (v 2)^2
def fibre (v : Spin) (q w : C2) := square v * (radialLinear q w).re^2 + (axis v q w)^2
def energy (v : Spin) (q w : C2) :=
  (ALE.surplus (square v) (flatNorm q) * (square v * (flatNorm q*flatNorm w) - fibre v q w) -
    ALE.deficit (square v) (flatNorm q) * fibre v q w) / flatNorm q

omit [FlatShape] in
theorem square_eq (v : Spin) : square v = magnitude v ^ 2 := by
  rw [magnitude_sq,horizontal_sq]; rfl

omit [FlatShape] in
theorem fibre_eq (h : Band v) (q w : C2) :
    square v * Complex.normSq (radialLinear (rotate (star (lift v)) q)
      (rotate (star (lift v)) w)) = fibre v q w := by
  rw [fibre,Complex.normSq_apply,rotated_re h,rotated_im h,square_eq]
  have e := h.pos
  field_simp

theorem energy_eq (h : Band v) (q w : C2) :
    square v * metricTail v (square v) q w = energy v q w := by
  let P := rotate (star (lift v))
  have a : square v * Complex.normSq (CanonicalForm.area (P q) (P w)) =
      square v * (flatNorm q*flatNorm w) - fibre v q w := by
    have e := flat_lagrange_identity (P q) (P w)
    rw [isometry h.star_unit,isometry h.star_unit] at e
    rw [←e,mul_add,←fibre_eq h]
    unfold P
    ring
  unfold metricTail ALE.endMetric energy
  rw [isometry h.star_unit,←mul_div_assoc,mul_sub,
    mul_left_comm (square v) (ALE.surplus _ _),a,
    mul_left_comm (square v) (ALE.deficit _ _),fibre_eq h]

end Ricci5.Horizon
