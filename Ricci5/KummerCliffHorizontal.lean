import Ricci5.KummerCliffModel

/-! # The projective plane coefficients on the bolt -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open BoltFrame (encode)
open Spatial (unit)
variable [FlatShape] {v w : Spin} {i j k : Fin 4} {p : C2} {x y : Space4}

omit [FlatShape] in
theorem along_plane (s t : ℝ) :
    encode.symm (s • (unit 0) + t • (unit 1)) = (⟨s,t⟩,0) := by
  apply Prod.ext
  · apply Complex.ext
    · change (s • unit 0 + t • unit 1 : Space4) 0 = s
      simp [Spatial.unit]
    change (s • unit 0 + t • unit 1 : Space4) 1 = t
    simp [Spatial.unit]
  apply Complex.ext
  · change (s • unit 0 + t • unit 1 : Space4) 2 = (0:ℂ).re
    simp [Spatial.unit]
  change (s • unit 0 + t • unit 1 : Space4) 3 = (0:ℂ).im
  simp [Spatial.unit]

theorem horizontal (l : magnitude v = 1) (s t : ℝ) (i j : ℂ) :
    Mark.affine v (encode.symm (s • unit 0 + t • unit 1)) (i,0) (j,0) =
      (1/(1+(s^2+t^2))^2:ℝ) * (star i * j).re := by
  rw [along_plane]
  simp [Mark.affine,Mark.bil,Residual.bundle_apply,HermitianCoframe.pair,verticalLinear,
    EHBolt.momentum,l,fibreSquare,CapMetric.weight,coefficient,Complex.normSq_apply, -Complex.ofReal_div, -Complex.ofReal_inv]
  ring

theorem axes (l : magnitude v = 1) (s t : ℝ) :
    model v (s • unit 0 + t • unit 1) 0 0 = 1/(1+(s^2+t^2))^2 ∧
    model v (s • unit 0 + t • unit 1) 1 1 = 1/(1+(s^2+t^2))^2 ∧
    model v (s • unit 0 + t • unit 1) 1 0 = 0 := by
  simp only [model, Matrix.of_apply, canonical]
  simp [horizontal l s t, -map_add, -map_smul]

end Ricci5.Cliff
