import Ricci5.EguchiHansonGlobalGreen

/-! L² assumptions on a field and its two differential images suffice
to integrate the complete Green formula against any other such field. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open Ricci5.EguchiHanson.Link
variable {a : ℝ} {P H : Field}

structure SquareField (a : ℝ) (H : Field) : Prop where
  normal : Nonempty (NormalTensor a H)
  left : LeftOn a H
  val : ∀ k i, MemLp (fun y => H (coords y) k i) 2 (metricEndVolume a a)
  image : ∀ k i, MemLp (fun y => tensorLichnerowicz a H (coords y) k i) 2
    (metricEndVolume a a)
  first : ∀ k, MemLp (fun y => delta a H (coords y) k) 2 (metricEndVolume a a)

namespace SquareField

theorem radial (p : SquareField a P) (ha : 0<a) (k : Fin 4) :
    MemLp (fun y => radialSymbol a P (coords y) k) 2 (metricEndVolume a a) := by
  have m : Measurable (fun y : EulerShell => (radialLength a y.1)⁻¹) := by
    unfold radialLength discRoot
    fun_prop
  refine (p.val k 0).of_le (m.aestronglyMeasurable.mul (p.val k 0).aestronglyMeasurable) ?_
  filter_upwards [ae_box ha] with y h
  have b : profile a y.1 ≤ 1 := sub_le_self _ (div_nonneg (by positivity) (by positivity))
  have l : Real.sqrt (profile a y.1) ≤ 1 := (Real.sqrt_le_sqrt b).trans_eq Real.sqrt_one
  change ‖(radialLength a y.1)⁻¹*P (coords y) k 0‖ ≤ _
  rw [norm_mul,radial_inverse ha h.1,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) l

theorem op (p : SquareField a P) (h : SquareField a H) :
    Integrable (operatorPair a P H) (metricEndVolume a a) := by
  unfold operatorPair contract colDot
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun k _ =>
    (p.val k i).integrable_mul (h.image k i)

theorem der (p : SquareField a P) (h : SquareField a H) :
    Integrable (derivativePair a P H) (metricEndVolume a a) := by
  unfold derivativePair dotProduct
  exact integrable_finset_sum _ fun k _ => (p.first k).integrable_mul (h.first k)

theorem boundary (p : SquareField a P) (h : SquareField a H) (ha : 0<a) :
    Integrable (boundaryPair a P H) (metricEndVolume a a) := by
  unfold boundaryPair dotProduct
  exact integrable_finset_sum _ fun k _ => (p.radial ha k).integrable_mul (h.first k)

theorem green (p : SquareField a P) (h : SquareField a H) (ha : 0<a) :
    (∫ y, operatorPair a P H y ∂metricEndVolume a a)=
      -4*(∫ y, derivativePair a P H y ∂metricEndVolume a a) :=
  complete_green ha p.normal.some h.normal.some p.left h.left (p.op h) (p.der h) (p.boundary h ha)

theorem symmetric (p : SquareField a P) (h : SquareField a H) (ha : 0<a) :
    (∫ y, operatorPair a P H y ∂metricEndVolume a a)=
      ∫ y, operatorPair a H P y ∂metricEndVolume a a := by
  rw [p.green h ha,h.green p ha]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => dotProduct_comm _ _)

theorem dissipative (p : SquareField a P) (ha : 0<a) :
    (∫ y, operatorPair a P P y ∂metricEndVolume a a) ≤ 0 := by
  rw [p.green p ha]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (integral_nonneg fun y => by
      change (0 : ℝ) ≤ ∑ k, delta a P (coords y) k * delta a P (coords y) k
      exact Finset.sum_nonneg fun k _ => mul_self_nonneg _)

end SquareField

end Ricci5.EguchiHanson.AngularForms.FrameJet
