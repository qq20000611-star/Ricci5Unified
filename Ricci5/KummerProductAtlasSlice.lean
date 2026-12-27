import Ricci5.KummerProductAtlasSample

/-! # Coordinate differentiability for time slices and their gradients -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j k : Ix} {c d : J}

def live (U : J → Field) (z : Y) : Fibre := fun c => U c z
def field (U : J → Field) (t : ℝ) (x : Space5) := build (live U (t,eu x))
def layer (U : J → Field) (z : Y) := spatial (field U z.1) (eu.symm z.2)

theorem field_smooth {m : WithTop ℕ∞} (s : ∀ c, ContDiffAt ℝ m (slice (U c) t) (eu x)) :
    ContDiffAt ℝ m (field U t) x :=
  Spatial.smooth (G:=fun x => sq (live U (t,eu x)))
    fun i j => (s (key i j)).comp x eu.contDiff.contDiffAt

theorem field_d (s : ∀ c, ContDiffAt ℝ 1 (slice (U c) t) (eu x)) (i : Ix) :
    fderiv ℝ (field U t) x (unit i) = build (fun c => ds i (U c) (t,eu x)) := by
  have h := (field_smooth s).differentiableAt one_ne_zero
  apply Spatial.ext
  intro k
  apply Spatial.ext
  intro j
  rw [build_unit]
  refine (Spatial.derivative (g:=fun y => sq (live U (t,eu y))) h (unit i) k j).trans ?_
  replace s := fun c => (s c).differentiableAt one_ne_zero

  change fderiv ℝ (slice (U (key k j)) t ∘ eu) x (unit i) = _
  rw [((s _).hasFDerivAt.comp x eu.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  unfold unit
  exact congrArg (fderiv ℝ (slice (U (key k j)) t) (eu x)) (eu_axis i)

end Ricci5.ProductAtlas
