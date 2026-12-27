import Ricci5.KummerB2MetricAtlas
import Ricci5.KummerB2Extension

/-! # Fibre coordinates and evaluation -/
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


def vector (w i x) (j : IX) : TangentSpace realModel (a.chart w i x) :=
  mfderiv 𝓘(ℝ,X) realModel (a.chart w i) x (EHMaximum.RealChart.ax j)

theorem gram (w i x) (hx : x ∈ ball (0:X) a.R) :
    (a.s w i ^ 2 • a.G w i x).PosDef ∧
    ∀ j k, (a.s w i ^ 2 • a.G w i x) j k =
      (a.P w).inner (a.chart w i x) (a.vector w i x j) (a.vector w i x k) := by
  obtain ⟨Y,t⟩ := a.site w i x hx
  have h := t.self_of_nhds
  exact ⟨h.pos, fun j k => (h.metric j k).trans (by rw [h.field,h.field]; rfl)⟩

def basis (w i x) (hx : x ∈ ball (0:X) a.R) :
    Module.Basis IX ℝ (TangentSpace realModel (a.chart w i x)) :=
  .mk (frame_independent (a.gram w i x hx).1 (a.gram w i x hx).2)
    (frame_span (a.gram w i x hx).1 (a.gram w i x hx).2).ge

theorem basis_eq (w i x) (hx : x ∈ ball (0:X) a.R) (j) :
    a.basis w i x hx j = a.vector w i x j := Module.Basis.mk_apply _ _ _

theorem eval_eq (w i x) (hx : x ∈ ball (0:X) a.R) (v : Section ref) (j) :
    a.s w i * a.read w i v x j = readReal v (a.chart w i x) (a.vector w i x j) := by
  obtain ⟨Y,t⟩ := a.site w i x hx
  have h := t.self_of_nhds
  have e := h.form (reindex ref (a.P w) v) j
  rw [h.field] at e
  exact e

theorem eq_iff (w i x) (hx : x ∈ ball (0:X) a.R) (u v : Section ref) :
    a.read w i u x = a.read w i v x ↔
      atPoint ref (a.chart w i x) u = atPoint ref (a.chart w i x) v := by
  constructor
  · intro h
    apply point_ext
    apply ContinuousLinearMap.ext
    intro z
    suffices e : (readReal u (a.chart w i x)).toLinearMap = (readReal v (a.chart w i x)).toLinearMap from DFunLike.congr_fun e z
    apply (a.basis w i x hx).ext
    intro j
    rw [basis_eq]
    exact (a.eval_eq w i x hx u j).symm.trans (by rw [h]; exact a.eval_eq w i x hx v j)
  · intro e
    funext j
    apply mul_left_cancel₀ (a.radius w i).ne'
    rw [a.eval_eq w i x hx,a.eval_eq w i x hx,read_congr _ e]

theorem onto (w i x) (hx : x ∈ ball (0:X) a.R) (b : X) :
    ∃ u, a.read w i u x = b := by
  let B := a.basis w i x hx
  obtain ⟨u,hu⟩ := realize_linear ref (a.chart w i x) (B.constr ℝ (a.s w i • b))
  refine ⟨u,funext fun j => mul_left_cancel₀ (a.radius w i).ne' ?_⟩
  rw [a.eval_eq w i x hx,← a.basis_eq w i x hx]
  exact (DFunLike.congr_fun hu (B j)).trans (B.constr_basis ℝ (a.s w i • b) j)

end MetricAtlas

end Ricci5.Kummer.AxialGauge.Intrinsic

