import Ricci5.KummerCircleDerivative

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The constant cap with its regular-sublevel boundary structure splits
smoothly into the axial circle and the regular four-dimensional sublevel
of the Kummer resolution. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter
open scoped Manifold ContDiff
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry DifferentialGeometry.Topology

def ReferenceFibre (b : Tip) (a : Cut) := {y : capOpen b | patchHeight b y≤a.val^2}
variable (b : Tip) (a : Cut)
instance : TopologicalSpace (ReferenceFibre b a) := inferInstanceAs (TopologicalSpace {y : capOpen b | patchHeight b y≤a.val^2})
instance : T2Space (ReferenceFibre b a) := inferInstanceAs (T2Space {y : capOpen b | patchHeight b y≤a.val^2})

def referenceFibreHomeomorph : ReferenceFibre b a ≃ₜ disk b a where
  toFun y := ⟨y.val.val,(disk_iff_capHeight b a _).mpr ⟨y.val.property,y.property⟩⟩
  invFun q := ⟨⟨q.val,((disk_iff_capHeight b a _).mp q.property).1⟩,((disk_iff_capHeight b a _).mp q.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

instance : CompactSpace (ReferenceFibre b a) := by
  letI : CompactSpace (disk b a) := isCompact_iff_compactSpace.mp (disk_isCompact b a)
  exact (referenceFibreHomeomorph b a).symm.compactSpace

def referenceFibreAtlas : SmoothBoundaryAtlas realModel 4 {y : capOpen b | patchHeight b y≤a.val^2} :=
  SmoothBoundaryAtlas.regularSublevel realModel (n:=3) (finrank_euclideanSpace_fin) (patchHeight_smooth b) (a.val^2)
    (fun _ hy => patchHeight_regular b a hy)

instance : ChartedSpace (EuclideanHalfSpace 4) (ReferenceFibre b a) := (referenceFibreAtlas b a).toChartedSpace
instance : IsManifold (𝓡∂ 4) ∞ (ReferenceFibre b a) := (referenceFibreAtlas b a).isManifold

theorem referenceFibre_smooth_inclusion :
    ContMDiff (𝓡∂ 4) realModel ∞ (fun y : ReferenceFibre b a => (y.val : capOpen b)) :=
  (referenceFibreAtlas b a).contMDiff_subtype_val

private def constantFibre (x : ConstantCap b a) : ReferenceFibre b a :=
  ⟨x.val.1,by
    change patchHeight b x.val.1≤a.val^2
    exact sub_nonpos.mp (show patchHeight b x.val.1-a.val^2≤0 from x.property)⟩

private theorem constantFibre_smooth : ContMDiff (𝓡∂ 5) (𝓡∂ 4) ∞ (constantFibre b a) := by
  let C := referenceFibreAtlas b a
  have hf := contMDiff_fst.comp (axialInclusion_smooth b _ (smoothConstant a))
  intro x
  let p := constantFibre b a x
  rw [contMDiffAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ((hf x).continuousAt),?_⟩
  have hit := C.mem_source p
  have atp := (C.ambientChart p).contMDiffOn_toFun.contMDiffAt ((C.ambientChart p).open_source.mem_nhds hit)
  apply (atp.comp x (hf x)).congr_of_eventuallyEq
  filter_upwards [(hf x).continuousAt.preimage_mem_nhds ((C.ambientChart p).open_source.mem_nhds hit)] with y hy
  change (C.chart p (constantFibre b a y)).val=C.ambientChart p (constantFibre b a y).val
  exact OpenPartialHomeomorph.restrictSubtypes_apply _ _ _ _ _ _ _ hy

def referenceProductDiffeomorph :
    Diffeomorph (𝓡∂ 5) ((𝓡 1).prod (𝓡∂ 4)) (ConstantCap b a) (Circle × ReferenceFibre b a) ∞ where
  toFun x := (basePoint b _ (smoothConstant a) x,constantFibre b a x)
  invFun p := ⟨(p.2.val,p.1),by
    change patchHeight b p.2.val-a.val^2≤0
    exact sub_nonpos.mpr (show patchHeight b p.2.val≤a.val^2 from p.2.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (basePoint_smooth b _ (smoothConstant a)).prodMk (constantFibre_smooth b a)
  contMDiff_invFun := by
    apply smooth_lift_sublevel b (smoothConstant a)
    exact ((referenceFibre_smooth_inclusion b a).comp contMDiff_snd).prodMk contMDiff_fst

theorem referenceProduct_coordinates (x : ConstantCap b a) :
    (Prod.map id (referenceFibreHomeomorph b a)) (referenceProductDiffeomorph b a x)=referenceProduct b a x := rfl

end Ricci5.Kummer.MovingDisk
