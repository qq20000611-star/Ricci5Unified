import Ricci5.KummerAxialRateSpatial

/-! # Time and axial derivatives commute with a constant tensor evaluation -/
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

def linear (P : Fibre →L[ℝ] ℝ) (U : J → Field) (y : Y) := P (live U y)

def first (U : J → Field) (z : Y) : Fibre := fun i => ds 0 (U i) z
def accel (U : J → Field) (z : Y) : Fibre := fun i => ds 0 (ds 0 (U i)) z
def velocity (U : J → Field) (z : Y) : Fibre := fun i => Puncture.tempo (U i) z

theorem dz (P : Fibre →L[ℝ] ℝ) (k : ∀ j, DifferentiableAt ℝ
    (AtlasHeat.slice (U j) t) x) :
    ds 0 (linear P U) (t,x) = P (first U (t,x)) := by
  have m := hasFDerivAt_pi.mpr
    (fun j => (k j).hasFDerivAt)
  exact congrArg (fun D : E →L[ℝ] ℝ => D (AxisHeat.e 0))
    (P.hasFDerivAt.comp x m).fderiv

theorem dzz (P : Fibre →L[ℝ] ℝ) (k : ∀ j, ContDiffAt ℝ 2
    (AtlasHeat.slice (U j) t) x) :
    ds 0 (ds 0 (linear P U)) (t,x) = P (accel U (t,x)) := by
  have e : AtlasHeat.slice (ds 0 (linear P U)) t =ᶠ[𝓝 x]
      AtlasHeat.slice (linear P (fun j => ds 0 (U j))) t := by
    filter_upwards [eventually_all.mpr (fun j => (k j).eventually (by simp))] with y h
    exact dz P (fun j => (h j).differentiableAt (by simp))
  exact (dx_congr e 0).trans
    (dz P (U:=fun j => ds 0 (U j)) (t:=t) (x:=x) (fun j => dx_diff (k j) 0))

theorem dt (P : Fibre →L[ℝ] ℝ)
    (k : ∀ j, DifferentiableAt ℝ (fun v => U j (v,x)) t) :
    HasDerivAt (fun v => linear P U (v,x)) (P (velocity U (t,x))) t :=
  P.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr (fun j => (k j).hasDerivAt))

end Ricci5.AxialRate
