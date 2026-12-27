import Ricci5.KummerAxialRateTest

/-! # Exact identity for the change from the central to the radial frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialRate

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {U : J → Field} {F : Field} {x : E} {z : Y} {r s t u v h : ℝ} {i : Ix} {j : J}
  {P : Fibre →L[ℝ] ℝ} {q : C2}

open Kummer.Main SpanGauge
open Microscope (sample Focus atTime angle)
open CapScale (dilate)
open Panel (Stage)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {A : Tensor}
    {f : Focus a} {i₀ : Tip} {d₀ : Bool}

def column (s : ℝ) (j : J) : Fibre →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp (assign (CapLens.frame s)).toContinuousLinearMap

omit [FlatShape] in
theorem shift (r : ℝ) (x y : E) :
    lateral (line r x y) = lateral x ∧ height (line r x y) = height x + r*y 0 := by
  have h : line r x y = flat (lateral x,height x+r*y 0) := by
    rw [line,←CapRead.angle_line]
    nth_rw 1 [←BaseMetric.split x]
    rw [←map_add,Prod.mk_add_mk,add_zero]
  rw [h]
  simp [lateral,height]

theorem apply_gain (a₀ : 0 < r) (d t u s : ℝ) (U : Tensor) (z y : Y) (j : J)
    (i₀ : Tip) (d₀ : Bool) (h : lateral z.2 = dilate s q) :
    column s j (live (Heart.view d t r u i₀ d₀ U)
      (z.1+s^2*y.1,line s z.2 y.2)) =
      d * Reframe.record (s*r) i₀ d₀ U
        (atTime (atTime t r z) (s*r) y) (angle (angle u r z) (s*r) y) q j := by
  have l : atTime t r (z.1+s^2*y.1,line s z.2 y.2) =
      atTime (atTime t r z) (s*r) y := by unfold atTime; dsimp; ring
  have e : angle u r (z.1+s^2*y.1,line s z.2 y.2) =
      angle (angle u r z) (s*r) y := by
    change u+r*height (line s z.2 y.2) = u+r*height z.2+s*r*y.2 0
    rw [(shift s z.2 y.2).2]; ring
  have g (y : Y) : live (Heart.view d t r u i₀ d₀ U) y =
      d • Reframe.record r i₀ d₀ U (atTime t r y) (angle u r y) (lateral y.2) :=
    funext fun k => Heart.read a₀ _ _ _ _ _ _ _ k
  rw [g,map_smul,l,e]
  change d * assign (CapLens.frame s) (Reframe.record _ _ _ _ _ _
    (lateral (line s z.2 y.2))) _ = _
  rw [(shift s z.2 y.2).1,h,Reframe.record,Reframe.record,←assign_comp,
    Reframe.frames,Reframe.dilate_comp,mul_comm r s]

end Ricci5.AxialRate
