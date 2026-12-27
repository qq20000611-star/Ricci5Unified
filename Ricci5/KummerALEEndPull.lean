import Ricci5.KummerALEEndBounds

/-! # The affine metric with the actual common shift on the flat cover -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate Quaternion
variable {p y j : C2} {c e : ℂ} {side : Bool}

variable [FlatShape]

theorem affine_energy (hb : 0 < b) (hp : p.2 ≠ 0) (d : Bool) (j : C2) :
    metricSquare b (squareCover p) (fderiv ℂ squareCover p j) =
      uncutEnergy b (coverFlat d p) (fderiv ℂ (coverFlat d) p j) := by
  have k : momentum b (squareCover p) = rad b (flatNorm (coverFlat d p))^2 := by
    rw [momentum,add_comm,fibreSquare,←radiusSq_square,radiusSq_cover d,rad_sq]
  rw [metricSquare,uncutEnergy,←k,energy_on_cover d (momentum_pos hb _).ne' _ hp]

def shifted (d : Bool) (b : ℝ) (u : Spin) (p v : C2) (z : ℝ) :=
  metricSquare b p (v + z • affineField d b u p)

theorem shifted_energy (hb : 0 < b) (hp : p.2 ≠ 0) (d : Bool) (j : C2) (u : Spin) (z : ℝ) :
    shifted d b u (squareCover p) (fderiv ℂ squareCover p j) z =
      uncutEnergy b (coverFlat d p)
        (fderiv ℂ (coverFlat d) p j + z • coverShift b u (coverFlat d p)) := by
  have e := affine_energy hb hp d (j + z • lifted d b u p)
  rw [map_add,LinearMapClass.map_smul_of_tower,lifted_square,map_add,LinearMapClass.map_smul_of_tower,lifted_flat] at e
  exact e

theorem marked_energy (hb : 0 < b) (hp : p.2 ≠ 0) (d : Bool) (j : C2) (u : Spin) (z : ℝ) :
    let y := coverFlat d p
    let v := fderiv ℂ (coverFlat d) p j + z • orbit u y
    shifted d b u (squareCover p) (fderiv ℂ squareCover p j) z =
      uncutEnergy b y (v - z • tiltError b u y) := by
  dsimp only
  rw [shifted_energy hb hp,←shift_error,smul_sub]
  congr 1
  abel

end Ricci5.ALE
