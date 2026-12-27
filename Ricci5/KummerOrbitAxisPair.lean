import Ricci5.KummerOrbitCollarProbe

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instAxisPairTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open private hermitian_pf from Ricci5.KummerTripleWedge

def axisLinear (x : C2) (q d : ℝ) (v w : C2) :=
  q/(CapMetric.weight x.1)^2 * (star v.1 * w.1).im +
  d/4 * (star (vertical x v) * vertical x w).im

theorem axisLinear_matrix (x : C2) (q d : ℝ) (v w : C2) :
    (matrixPair (coframeMatrix (q/(CapMetric.weight x.1)^2) (d/4) (CapMetric.weight x.1)
      (coefficient x)) v w).im = axisLinear x q d v w := by
  let A := q/(CapMetric.weight x.1)^2
  let B := d/4
  have a : matrixPair (coframeMatrix A B (CapMetric.weight x.1) (coefficient x)) v w =
      (A:ℂ)*(star v.1*w.1) + (B:ℂ)*(star (vertical x v)*vertical x w) := by
    simp only [matrixPair,coframeMatrix,vertical,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.normSq_eq_conj_mul_self,star_add,star_mul,Complex.star_def,
      Complex.conj_ofReal,Complex.conj_conj]
    ring
  rw [a]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,axisLinear,A,B]

def axisSlope (P : BackgroundScale) (x : C2) := capD P.a P.S x / capQ P.a P.S x

theorem reference_linear (P : BackgroundScale) (b : Tip) (s : Bool) (e : ℍ) (x v w : C2) :
    dOne (referenceOne P (.cap b s) e) x ![v,w] =
      e.imI * axisLinear x (capQ P.a P.S x) (axisSlope P x) v w +
      e.imJ*(chartForm s v w).re + e.imK*(chartForm s v w).im := by
  rw [reference_value]
  have g : capD P.a P.S x / (4 * capQ P.a P.S x) = axisSlope P x / 4 := by
    unfold axisSlope
    ring
  simp only [chartFrame,←background_matrix_pair,backgroundMatrix,CapMetric.matrix,g,axisLinear_matrix]
  rfl

theorem axisLinear_pf {B : Two} (x : C2) (s : Bool) (q d j k : ℝ)
    (h : ∀ v w, B ![v,w] = axisLinear x q d v w +
      j*(chartForm s v w).re + k*(chartForm s v w).im) :
    formPf B = (q*d + j^2+k^2)/4 := by
  let A := coframeMatrix (q/(CapMetric.weight x.1)^2) (d/4) (CapMetric.weight x.1) (coefficient x)
  let c : ℂ := if s then 1/2 else -(1/2)
  have hn : Complex.normSq c = 1/4 := by cases s <;> norm_num [c,Complex.normSq_apply]
  have eq (v w) : B ![v,w] = (imaginary 1 j k).imI*(matrixPair A v w).im +
      (imaginary 1 j k).imJ*(c*area v w).re + (imaginary 1 j k).imK*(c*area v w).im := by
    rw [h,show (matrixPair A v w).im = _ from axisLinear_matrix x q d v w]
    simp only [imaginary,one_mul]
    rfl
  unfold formPf
  simp_rw [eq]
  rw [hermitian_pf,hn,show A.determinant = _ from coframe_determinant _ _ _ _]
  simp only [imaginary]
  field_simp [(weight_pos x.1).ne']
  ring

theorem reference_axis_cross (P Q : BackgroundScale) (b : Tip) (s : Bool) (x : C2) (e : ℍ) :
    formPfCross (dOne (referenceOne P (.cap b s) e) x)
      (dOne (referenceOne Q (.cap b s) (component 0)) x) =
    e.imI * (capQ P.a P.S x * axisSlope Q x + capQ Q.a Q.S x * axisSlope P x) / 4 := by
  have a := capQ_pos P.ha P.hS x
  have d := capQ_pos Q.ha Q.hS x
  unfold formPfCross
  rw [axisLinear_pf x s (e.imI * capQ P.a P.S x + capQ Q.a Q.S x)
    (e.imI * axisSlope P x + axisSlope Q x) e.imJ e.imK (by
      intro v w
      rw [ContinuousAlternatingMap.add_apply,reference_linear,reference_linear]
      norm_num [component,imaginary,axisLinear]
      ring)]
  simp only [formPf,cap_pf,component,imaginary,axisSlope]
  norm_num
  field_simp
  ring

end Ricci5.Kummer.Forms.IndependentMarking
