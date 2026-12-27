import Ricci5.KummerReadSmooth
import Ricci5.KummerCovectorPoisson
import DifferentialGeometry.Tensor.RSTensor.Coordinates.BundleBasis

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth chartwise complex covector on the Kummer surface determines
a genuine smooth real covector. The map is inverse to reading the real
tensor in complex coordinates. -/
noncomputable section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor.Multilinear
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight HodgeAffine Concentration

def writeReal (u : OneForm) (x : Resolved) : TangentSpace realModel x →L[ℝ] ℝ :=
  Complex.reCLM.comp (((u x).restrictScalars ℝ).comp (complexTangent x).toContinuousLinearMap)

private theorem writeReal_smooth {u : OneForm} (hu : SmoothInCharts u) (y : Resolved)
    (V : (x : Resolved) → TangentSpace realModel x)
    (hv : ContMDiffAt realModel realModel.tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle realModel Resolved)) y) :
    ContMDiffAt realModel 𝓘(ℝ,ℝ) ∞ (fun x => writeReal u x (V x)) y := by
  let F := Classical.choice (surfaceFrame_nonempty y)
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have hp := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  have hd : F.chart y ∈ F.index.domain := by
    rw [← F.index.chart_target]
    exact F.chart.map_source F.in_source
  have hr := ((hu F.index).contDiffAt (F.index.domain_open.mem_nhds hd)).contMDiffAt.comp y hp
  have hc := hr.prodMk_space (vector_coordinates_smoothAt F V hv)
  have smooth : ContDiff ℝ ∞ (fun p : C2 × C2 => (covPair p.1 p.2).re) :=
    Complex.reCLM.contDiff.comp ((contDiff_fst.fst.mul contDiff_snd.fst).add
      (contDiff_fst.snd.mul contDiff_snd.snd))
  apply (smooth.contDiffAt.contMDiffAt.comp y hc).congr_of_eventuallyEq
  filter_upwards [F.chart.open_source.mem_nhds F.in_source] with x hx
  obtain ⟨p,rfl⟩ := F.index.source_rep hx
  let E := F.index.atParam p
  let z : C2 := mfderiv realModel complexCoordinatesModel F.chart (F.index.param p) (V _)
  have e : E.components.symm z = complexTangent _ (V _) :=
    (E.components.symm_apply_eq).mpr (complexTangent_in_chart E (V _)).symm
  change (u _ (complexTangent _ (V _))).re =
    (covPair (representative u F.index (F.chart (F.index.param p))) z).re
  rw [show F.chart (F.index.param p) = p.val from F.index.chart_param p,
    representative_at u F.index p,chart_eval,e]

def writeTensor (u : OneForm) (x : Resolved) : TensorRSSpace 0 1 realModel x :=
  TensorRSSpace.ofCLM <| LinearMap.toContinuousLinearMap
    { toFun := fun a : Tensor0SSpace 0 realModel x =>
        a 0 • dualToCotangent (I:=realModel) (writeReal u x).toLinearMap
      map_add' := by intro a b; simp [add_smul]
      map_smul' := by intro c a; simp [smul_smul] }

private theorem writeTensor_eval (u : OneForm) (x : Resolved) (a : Tensor0SSpace 0 realModel x)
    (v : Fin 1 → TangentSpace realModel x) :
    writeTensor u x a v = a 0 * writeReal u x (v 0) := by
  rfl

private theorem writeTensor_smooth {u : OneForm} (hu : SmoothInCharts u) :
    ContMDiff realModel (realModel.prod 𝓘(ℝ,TensorRSModel 0 1 ℝ R4)) ∞
      (fun x : Resolved => (⟨x,writeTensor u x⟩ :
        TotalSpace (TensorRSModel 0 1 ℝ R4) (fun x : Resolved => TensorRSSpace 0 1 realModel x))) := by
  intro x
  rw [contMDiffAt_section]
  let b := Module.finBasis ℝ R4
  apply contMDiffAt_tensorRSModel_of_apply_basis_eval_basis b
  intro ρ σ
  let β : Tensor0SModel 0 ℝ R4 := (continuousMultilinearMapBasis (𝕜:=ℝ) (F:=R4) b 0) ρ
  let v : Fin 1 → R4 := fun j => b (σ j)
  let e := trivializationAt R4 (TangentSpace realModel (M:=Resolved)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let V (y : Resolved) : TangentSpace realModel y := e.symmL ℝ y (v 0)
  have hv : ContMDiffAt realModel realModel.tangent ∞
      (fun y => (⟨y,V y⟩ : TangentBundle realModel Resolved)) x :=
    (e.contMDiffOn_symmL_section (v 0)).contMDiffAt (e.open_baseSet.mem_nhds hx)
  have hc : ContMDiffAt realModel 𝓘(ℝ,ℝ) ∞ (fun _ : Resolved => β 0) x := contMDiffAt_const
  apply (hc.mul (writeReal_smooth hu x V hv)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  refine (TensorRSSpace.trivializationAt_apply 0 1 hy (writeTensor u y) β v).trans ?_
  rw [writeTensor_eval]
  have eq : Tensor0SSpace.constInChart (I:=realModel) 0 x β y 0 = β 0 := by
    rw [Tensor0SSpace.constInChart_apply 0 hy]
    exact congrArg β (Subsingleton.elim _ _)
  exact congrArg (fun r : ℝ => r * writeReal u y (V y)) eq

def writeCovector (P : BackgroundScale) {u : OneForm} (hu : SmoothInCharts u) : Covector P :=
  ⟨⟨writeTensor u,writeTensor_smooth hu⟩,HasCompactSupport.of_compactSpace _⟩

theorem read_writeCovector (P : BackgroundScale) {u : OneForm} (hu : SmoothInCharts u) :
    readForm (writeCovector P hu) = u := by
  have re (y : Resolved) (v : SurfaceTangent y) :
      (readForm (writeCovector P hu) y v).re = (u y v).re := by
    obtain ⟨w,rfl⟩ := (complexTangent y).surjective v
    rw [read_eval]
    change 1 * (u y (complexTangent y w)).re = _
    exact one_mul _
  funext y
  apply ContinuousLinearMap.ext
  intro v
  apply Complex.ext (re y v)
  simpa [map_smul] using re y (Complex.I • v)

theorem write_form (P : BackgroundScale) {u : OneForm} (hu : SmoothInCharts u) :
    ∃ T : Covector P, readForm T = u :=
  ⟨writeCovector P hu,read_writeCovector P hu⟩

end Ricci5.Kummer.RealGeometry
