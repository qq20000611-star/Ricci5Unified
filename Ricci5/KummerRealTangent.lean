import Ricci5.KummerKahlerBackground
import Ricci5.KummerCoordinateBasis
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The four-dimensional real manifold underlying the holomorphic Kummer
atlas. The tangent identification is made via actual manifold derivatives;
its matrix on overlaps is the real restriction of the holomorphic Jacobian. -/
noncomputable section
open Set Filter Function Topology
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm

abbrev R4 := EuclideanSpace ℝ (Fin 4)
abbrev complexCoordinatesModel := 𝓘(ℝ, C2)
def toR4 : C2 ≃L[ℝ] R4 := RealCoordinates.identification
abbrev realModel := complexCoordinatesModel.transContinuousLinearEquiv toR4

instance : realModel.Boundaryless := by
  constructor
  rw [ModelWithCorners.transContinuousLinearEquiv_range]
  simp [toR4.surjective.range_eq]

theorem realChart_smooth {y : Resolved} (F : SurfaceFrame y) :
    ContMDiffOn realModel complexCoordinatesModel (⊤ : ℕ∞) F.chart F.chart.source := by
  apply (ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_left (e:=toR4)).2
  exact contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=complexCoordinatesModel) F.mem_atlas)

theorem realChart_symm_smooth {y : Resolved} (F : SurfaceFrame y) :
    ContMDiffOn complexCoordinatesModel realModel (⊤ : ℕ∞) F.chart.symm F.chart.target := by
  apply (ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right (e:=toR4)).2
  exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I:=complexCoordinatesModel) F.mem_atlas)

def forward {y : Resolved} (F : SurfaceFrame y) : TangentSpace realModel y →L[ℝ] C2 :=
  mfderiv realModel complexCoordinatesModel F.chart y

def backward {y : Resolved} (F : SurfaceFrame y) : C2 →L[ℝ] TangentSpace realModel y :=
  mfderiv complexCoordinatesModel realModel F.chart.symm (F.chart y)

private theorem chart_at {y : Resolved} (F : SurfaceFrame y) :
    MDifferentiableAt realModel complexCoordinatesModel F.chart y :=
  ((realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)).mdifferentiableAt (by simp)

private theorem symm_at {y : Resolved} (F : SurfaceFrame y) :
    MDifferentiableAt complexCoordinatesModel realModel F.chart.symm (F.chart y) :=
  ((realChart_symm_smooth F).contMDiffAt
    (F.chart.open_target.mem_nhds (F.chart.map_source F.in_source))).mdifferentiableAt (by simp)

def realFrame {y : Resolved} (F : SurfaceFrame y) : TangentSpace realModel y ≃L[ℝ] C2 :=
  ContinuousLinearEquiv.equivOfInverse (forward F) (backward F)
    (by
      have e : F.chart.symm ∘ F.chart =ᶠ[𝓝 y] id := by
        filter_upwards [F.chart.open_source.mem_nhds F.in_source] with x hx using F.chart.left_inv hx
      have eqn := e.mfderiv_eq (I:=realModel) (I':=realModel)
      rw [mfderiv_comp y (symm_at F) (chart_at F),mfderiv_id] at eqn
      exact fun v => congrArg (fun l : TangentSpace realModel y →L[ℝ] TangentSpace realModel y => l v) eqn)
    (by
      have e : F.chart ∘ F.chart.symm =ᶠ[𝓝 (F.chart y)] id := by
        filter_upwards [F.chart.open_target.mem_nhds (F.chart.map_source F.in_source)] with x hx using F.chart.right_inv hx
      have eqn := e.mfderiv_eq (I:=complexCoordinatesModel) (I':=complexCoordinatesModel)
      have h : MDifferentiableAt realModel complexCoordinatesModel F.chart (F.chart.symm (F.chart y)) :=
        by rw [F.chart.left_inv F.in_source]; exact chart_at F
      rw [mfderiv_comp (F.chart y) h (symm_at F),F.chart.left_inv F.in_source,mfderiv_id] at eqn
      exact fun v => congrArg (fun l : C2 →L[ℝ] C2 => l v) eqn)

theorem realFrame_change {y : Resolved} (F G : SurfaceFrame y) (v : TangentSpace realModel y) :
    realFrame G v=fderiv ℂ (G.chart ∘ F.chart.symm) F.parameter.val (realFrame F v) := by
  have e : (G.chart ∘ F.chart.symm) ∘ F.chart =ᶠ[𝓝 y] G.chart := by
    filter_upwards [F.chart.open_source.mem_nhds F.in_source] with x hx
    simp only [comp_apply,F.chart.left_inv hx]
  have hj : F.chart.symm (F.chart y)∈G.chart.source := by rw [F.chart.left_inv F.in_source]; exact G.in_source
  have a := atlas_change_analytic F.mem_atlas G.mem_atlas (F.chart.map_source F.in_source) hj
  have da := ((a.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)
  have hd := e.mfderiv_eq (I:=realModel) (I':=complexCoordinatesModel)
  rw [mfderiv_comp y da.differentiableAt.mdifferentiableAt (chart_at F),mfderiv_eq_fderiv,da.fderiv] at hd
  rw [←F.value]
  exact congrArg (fun l : TangentSpace realModel y →L[ℝ] C2 => l v) hd.symm

def complexTangent (y : Resolved) : TangentSpace realModel y ≃L[ℝ] SurfaceTangent y :=
  let F := Classical.choice (surfaceFrame_nonempty y)
  (realFrame F).trans (ContinuousLinearEquiv.equivOfInverse
    (F.components.symm.toContinuousLinearMap.restrictScalars ℝ)
    (F.components.toContinuousLinearMap.restrictScalars ℝ)
    (fun v => F.components.apply_symm_apply v) (fun v => F.components.symm_apply_apply v))

theorem complexTangent_in_chart {y : Resolved} (F : SurfaceFrame y) (v : TangentSpace realModel y) :
    F.components (complexTangent y v)=realFrame F v := by
  let G := Classical.choice (surfaceFrame_nonempty y)
  rw [G.components_change F,realFrame_change G F]
  congr 1
  exact G.components.apply_symm_apply _

end Ricci5.Kummer.RealGeometry
