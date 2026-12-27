import Ricci5.KummerALEEndPull

/-! # Fourth order factorization for the actual tilted horizontal metric -/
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

open Kummer.Forms
variable {ε : ℝ}

theorem orbit_param (r : ℝ) (u : Spin) (y : C2) : orbit (r • u) y = r • orbit u y := by
  apply quat.injective
  rw [orbit_quaternion,map_smul,map_smul,orbit_quaternion,Algebra.smul_mul_assoc,smul_comm]

theorem endVector_linear (ε r : ℝ) (u : Spin) (y : C2) :
    endVector ε (r • u) y = r • endVector ε u y := by
  have h : planarPart (r • u) = r • planarPart u := by
    funext i
    fin_cases i <;> simp [planarPart]
  rw [endVector,h,orbit_param,smul_comm,endVector]

theorem flat_sub (y j : C2) (ε : ℝ) :
    flatNorm (j - ε • y) - flatNorm j =
      ε * (ε * flatNorm y - 2*(radialLinear y j).re) := by
  simp [flatNorm,radialLinear,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

def translated (z : EndPoint) := z.2.2.1 - z.1 • (endData z).2

def tiltedData (z : EndPoint) :=
  endMetric z.1 z.2.1 (translated z) +
    (z.1 * flatNorm (endData z).2 - 2*(radialLinear (endData z).2 z.2.2.1).re)

variable [FlatShape]

theorem tilted_scale (hr : 0 < r) (hw : 0 < flatNorm y) (b : ℝ) (u : Spin) (j : C2) (d : ℝ) :
    uncutEnergy b (r • y) (j - d • tiltError b u (r • y)) - flatNorm j =
      b^2/r^4 * tiltedData (b^2/r^4,y,j,(d*r) • u) := by
  let m : EndPoint := (b^2/r^4,y,j,(d*r) • u)
  have i : j - d • tiltError b u (r • y) = translated m := by
    rw [shift_scale hr hw]
    dsimp only [translated,m,endData]
    rw [endVector_linear,smul_smul,smul_smul,mul_left_comm]
  rw [i]
  calc
    _ = (uncutEnergy b (r • y) (translated m) - flatNorm (translated m)) +
        (flatNorm (translated m) - flatNorm j) := by ring
    _ = _ := by
      rw [metric_scale hr hw]
      change _ + (flatNorm (j - m.1 • (endData m).2) - flatNorm j) = _
      rw [flat_sub,tiltedData,mul_add]

theorem shifted_scale (hb : 0 < b) (hp : p.2 ≠ 0) (d : Bool)
    (hr : 0 < r) (hw : 0 < flatNorm y) (ey : coverFlat d p = r • y)
    (u : Spin) (j : C2) (s : ℝ) :
    let v := fderiv ℂ (coverFlat d) p j + s • orbit u (coverFlat d p)
    shifted d b u (squareCover p) (fderiv ℂ squareCover p j) s - flatNorm v =
      b^2/r^4 * tiltedData (b^2/r^4,y,v,(s*r) • u) := by
  rw [marked_energy hb hp,ey]
  exact tilted_scale hr hw b u _ s

end Ricci5.ALE
