import Ricci5.KummerALEEnd

/-! # Factored error of the metric and shifts on normalized annuli -/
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

def uncutEnergy (b : ℝ) (y j : C2) :=
  flatEnergy (rad b (flatNorm y)^2) 1 y j

def endMetric (ε : ℝ) (y j : C2) :=
  (surplus ε (flatNorm y) * Complex.normSq (CanonicalForm.area y j) -
   deficit ε (flatNorm y) * Complex.normSq (radialLinear y j)) / flatNorm y

def endVector (ε : ℝ) (u : Spin) (y : C2) :=
  deficit ε (flatNorm y) • orbit (planarPart u) y

theorem orbit_scale (r : ℝ) (u : Spin) (y : C2) : orbit u (r • y) = r • orbit u y := by
  apply quat.injective
  rw [orbit_quaternion,map_smul,map_smul,orbit_quaternion,Algebra.mul_smul_comm,smul_comm]

variable [FlatShape]

theorem shift_scale (hr : 0 < r) (hw : 0 < flatNorm y) (b : ℝ) (u : Spin) :
    tiltError b u (r • y) = (b^2/r^4*r) • endVector (b^2/r^4) u y := by
  rw [tiltError,Annular.flatNorm_scale,loss_eq hr hw,orbit_scale,endVector,
    smul_smul,smul_smul,mul_right_comm]

theorem uncut_scale (hr : 0 < r) (y j : C2) (b : ℝ) :
    uncutEnergy b (r • y) j =
      flatEnergy (root (b^2/r^4) (flatNorm y)) 1 y j := by
  have p : CanonicalForm.area (r • y) j = r • CanonicalForm.area y j ∧
      radialLinear (r • y) j = r • radialLinear y j := by
    simp only [CanonicalForm.area,radialLinear,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,
      star_mul,Complex.star_def,Complex.conj_ofReal]
    constructor <;> ring
  simp only [uncutEnergy,flatEnergy,Annular.flatNorm_scale,rescale_end hr,p.1,p.2,
    Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal,mul_pow,div_eq_mul_inv]
  field_simp

theorem metric_factor (h : 0 < flatNorm y) (k : 0 ≤ ε) (j : C2) :
    flatEnergy (root ε (flatNorm y)) 1 y j - flatNorm j = ε * endMetric ε y j := by
  let w := flatNorm y
  let q := root ε w
  let A := Complex.normSq (CanonicalForm.area y j)
  let B := Complex.normSq (radialLinear y j)
  have n : 0 < w := h
  have o : 0 < q := root_pos k h
  have e : flatNorm j = (A+B)/w := by
    rw [eq_div_iff n.ne',mul_comm]; exact (flat_lagrange_identity y j).symm
  rw [e,flatEnergy]
  calc
    _ = ((q/w-1)*A - (1-w/q)*B)/w := by
      change q/w^2*A + 1/q*B - (A+B)/w = _
      field_simp
      ring
    _ = _ := by
      rw [show q/w = _ from (ratios k n).1,show w/q = _ from (ratios k n).2]
      unfold endMetric
      dsimp only [A,B,w]
      ring

theorem metric_scale (hr : 0 < r) (hw : 0 < flatNorm y) (b : ℝ) (j : C2) :
    uncutEnergy b (r • y) j - flatNorm j = b^2/r^4 * endMetric (b^2/r^4) y j := by
  rw [uncut_scale hr,metric_factor hw (by positivity)]

end Ricci5.ALE
