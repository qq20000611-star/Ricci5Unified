import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Ricci5.KummerBiholomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The coordinates of actual mathlib tangent vectors. A chart change and a
translation act on these vectors by their Fréchet and manifold derivatives. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer

abbrev complexModel := 𝓘(ℂ, ComplexPlane)
abbrev SurfaceTangent (y : Resolved) := TangentSpace complexModel y

structure SurfaceFrame (y : Resolved) where
  index : ChartIndex
  parameter : index.domain
  at_point : index.param parameter=y

namespace SurfaceFrame

variable {y : Resolved}
def chart (F : SurfaceFrame y) : OpenPartialHomeomorph Resolved ComplexPlane :=
  @ChartIndex.chart _ F.index ⟨F.parameter⟩

theorem mem_atlas (F : SurfaceFrame y) : F.chart∈atlas ComplexPlane Resolved :=
  @ChartIndex.mem_atlas _ F.index ⟨F.parameter⟩

theorem in_source (F : SurfaceFrame y) : y∈F.chart.source :=
  Eq.mp (congrArg (fun z => z∈F.chart.source) F.at_point) (@ChartIndex.param_mem_source _ F.index ⟨F.parameter⟩ F.parameter)

theorem value (F : SurfaceFrame y) : F.chart y=F.parameter.val :=
  (congrArg F.chart F.at_point.symm).trans (@ChartIndex.chart_param _ F.index ⟨F.parameter⟩ F.parameter)

def components (F : SurfaceFrame y) : SurfaceTangent y ≃L[ℂ] ComplexPlane :=
  (mdifferentiable_of_mem_atlas (I:=complexModel) F.mem_atlas).mfderiv F.in_source

theorem components_change (F G : SurfaceFrame y) (v : SurfaceTangent y) :
    G.components v=fderiv ℂ (G.chart ∘ F.chart.symm) F.parameter.val (F.components v) := by
  have hloc : (G.chart ∘ F.chart.symm) ∘ F.chart =ᶠ[𝓝 y] G.chart := by
    filter_upwards [F.chart.open_source.mem_nhds F.in_source] with x hx
    simp only [comp_apply,F.chart.left_inv hx]
  have hi := F.chart.map_source F.in_source
  have hj : F.chart.symm (F.chart y)∈G.chart.source := by rw [F.chart.left_inv F.in_source]; exact G.in_source
  have h := atlas_change_analytic F.mem_atlas G.mem_atlas hi hj
  have H := hloc.mfderiv_eq (I:=complexModel) (I':=complexModel)
  rw [mfderiv_comp y (h.differentiableAt (by simp)).mdifferentiableAt (mdifferentiableAt_atlas F.mem_atlas F.in_source),
    mfderiv_eq_fderiv,F.value] at H
  exact congrArg (fun l : SurfaceTangent y →L[ℂ] ComplexPlane => l v) H.symm

def shift (F : SurfaceFrame y) (b : Tip) : SurfaceFrame (resolvedShift b y) where
  index := F.index.shifted b
  parameter := F.index.shiftInput b F.parameter
  at_point := (F.index.shifted_param b F.parameter).symm.trans (congrArg (resolvedShift b) F.at_point)

theorem shifted_components (F : SurfaceFrame y) (b : Tip) (v : SurfaceTangent y) :
    (F.shift b).components (mfderiv complexModel complexModel (resolvedShift b) y v)=F.components v := by
  let G := F.shift b
  have hloc : G.chart ∘ resolvedShift b =ᶠ[𝓝 y] F.chart := by
    letI : Nonempty F.index.domain := ⟨F.parameter⟩
    letI : Nonempty (F.index.shifted b).domain := ⟨F.index.shiftInput b F.parameter⟩
    filter_upwards [F.chart.open_source.mem_nhds F.in_source] with x hx
    obtain ⟨p,hp⟩ := F.index.source_rep hx
    change (F.index.shifted b).chart (resolvedShift b x)=F.index.chart x
    rw [←hp,F.index.shifted_param,(F.index.shifted b).chart_param,F.index.chart_param]
    rfl
  have H := hloc.mfderiv_eq (I:=complexModel) (I':=complexModel)
  rw [mfderiv_comp y (mdifferentiableAt_atlas G.mem_atlas G.in_source)
    ((resolvedShift_analytic b).mdifferentiable (by simp) y)] at H
  exact congrArg (fun l : SurfaceTangent y →L[ℂ] ComplexPlane => l v) H

end SurfaceFrame

end Ricci5.Kummer
