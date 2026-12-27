import Ricci5.KummerRoughSite
import Ricci5.KummerScalarCoordinates
import Ricci5.KummerSchauderPatch

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The same tangent vector, evaluated in two parametrizations.
The test function is arbitrary, so the lemma applies to the real
part of a covector and to the quadratic form of a metric. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem test_frame (D : Energy) {y : Resolved} (G : SurfaceFrame y) (v : C2) :
    D y (G.components.symm v) =
      D (G.index.param G.parameter) ((G.index.atParam G.parameter).components.symm v) := by
  rcases G with ⟨j,q,rfl⟩
  rfl

theorem test_frame_change (D : Energy) {i j : ChartIndex}
    (p : i.domain) (q : j.domain) (e : j.param q = i.param p) (v : C2) :
    D (i.param p) ((i.atParam p).components.symm v) =
      D (j.param q) ((j.atParam q).components.symm
        (fderiv ℂ (@ChartIndex.chart _ j ⟨q⟩ ∘ (@ChartIndex.chart _ i ⟨p⟩).symm) p.val v)) := by
  let A := i.atParam p
  let B : SurfaceFrame (i.param p) := ⟨j,q,e⟩
  have eq := A.components_change B (A.components.symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at eq
  have out := test_frame D B (B.components (A.components.symm v))
  rw [ContinuousLinearEquiv.symm_apply_apply,eq] at out
  exact out

theorem site_tangent {i j : ChartIndex} (p : i.domain) (q : j.domain)
    (e : j.param q = i.param p) {φ ψ : E → C2} {F : E → E} {x : E}
    (hx : φ x = p.val) (dφ : DifferentiableAt ℝ φ x)
    (dψ : DifferentiableAt ℝ ψ (F x)) (dF : DifferentiableAt ℝ F x)
    (germ : ∀ᶠ z in 𝓝 x, ψ (F z) =
      (@ChartIndex.chart _ j ⟨q⟩ ∘ (@ChartIndex.chart _ i ⟨p⟩).symm) (φ z))
    (D : Energy) (w : E) :
    D (i.param p) ((i.atParam p).components.symm (fderiv ℝ φ x w)) =
      D (j.param q) ((j.atParam q).components.symm (fderiv ℝ ψ (F x) (fderiv ℝ F x w))) := by
  let H := @ChartIndex.chart _ j ⟨q⟩ ∘ (@ChartIndex.chart _ i ⟨p⟩).symm
  have dh : DifferentiableAt ℂ H (φ x) := by
    rw [hx]
    exact (RadialHodge.chart_change_hol (i.atParam p)
      (⟨j,q,e⟩ : SurfaceFrame (i.param p))).differentiableAt (by simp)
  have he : ψ ∘ F =ᶠ[𝓝 x] H ∘ φ := germ
  have deriv := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x dψ dF,fderiv_comp x (dh.restrictScalars ℝ) dφ,
    dh.fderiv_restrictScalars ℝ,hx] at deriv
  have a := congrArg (fun L : E →L[ℝ] C2 => L w) deriv
  change fderiv ℝ ψ (F x) (fderiv ℝ F x w) = fderiv ℂ H p.val (fderiv ℝ φ x w) at a
  rw [a]
  exact test_frame_change D p q e _

end Ricci5.Kummer.RealGeometry
