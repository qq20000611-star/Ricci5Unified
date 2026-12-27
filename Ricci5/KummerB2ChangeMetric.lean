import Ricci5.KummerB2ChangeFrame

/-! # The overlap formula for the metric from the same frames -/
noncomputable section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor.Multilinear
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Metric (ball)
variable [FlatShape] {Ω ι : Type*} {ref : Metric}
open Matrix
namespace MetricAtlas
variable (a : MetricAtlas Ω ι ref)

open Schauder.SecondOrder.Change
open EHMaximum.RealChart (ax)
variable {w : Ω} {i k : ι} {x : X} {F : X → X}


private theorem gram_change (y : Resolved) (P : Metric)
    (Y : IX → TangentSpace realModel y) (J G : Mx)
    (hG : ∀ j l, G j l = P.inner y (Y j) (Y l)) (j l : IX) :
    P.inner y (∑ r, J r j • Y r) (∑ t, J t l • Y t) = (Jᵀ * G * J) j l := by
  simp only [Matrix.mul_apply,transpose_apply,hG,Finset.sum_mul]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul,smul_eq_mul,map_sum]
  simp only [_root_.sum_apply,map_smul,_root_.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

theorem change_metric (hx : x ∈ ball 0 a.R) (hy : F x ∈ ball 0 a.R)
    (h : ContDiffAt ℝ ∞ F x) (e : (a.chart w i : X → Resolved) =ᶠ[𝓝 x] (a.chart w k) ∘ F) :
    a.s w i ^ 2 • a.G w i x = Local.pb F (fun z => a.s w k ^ 2 • a.G w k z) x := by
  ext j l
  rw [(a.gram w i x hx).2]
  have r := a.change_vector hy h e
  have q : a.chart w i x = a.chart w k (F x) := e.eq_of_nhds
  have z := congrArg₂ (fun (y : Resolved) (p : R4 × R4) => (a.P w).inner y p.1 p.2)
    q (congrArg₂ (@Prod.mk R4 R4) (r j) (r l))
  exact z.trans (gram_change _ (a.P w) _ (jac F x) _ (a.gram w k (F x) hy).2 j l)

end MetricAtlas

end Ricci5.Kummer.AxialGauge.Intrinsic

