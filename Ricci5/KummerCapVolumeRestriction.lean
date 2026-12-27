import Ricci5.KummerCapMaterialMetric
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
import DifferentialGeometry.Analysis.Integration.Measure.Boundary
import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The volume of the metric induced on the closed Kummer cap pushes
forward to ambient volume on its strict interior. In particular, fibre
disintegration does not introduce mass on the moving lateral face. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

variable (b : Tip) {A : Circle → Cut} (hA : SmoothCut A)

def strictCap : TopologicalSpace.Opens (AxialPatch b) :=
  ⟨{x | axialHeight b A x<0},isOpen_lt (axialHeight_smooth b hA).continuous continuous_const⟩

private def strictInc (x : strictCap b hA) : AxialTruncation b A hA :=
  ⟨x.val, le_of_lt (show axialHeight b A x.val<0 from x.property)⟩

private theorem strictInc_open : _root_.Topology.IsOpenEmbedding (strictInc b hA) := by
  change _root_.Topology.IsOpenEmbedding (Set.inclusion
    (show (strictCap b hA : Set (AxialPatch b))⊆axialDisk b A from fun x hx =>
      le_of_lt (show axialHeight b A x<0 from hx)))
  apply _root_.Topology.IsOpenEmbedding.inclusion
  exact (strictCap b hA).isOpen.preimage continuous_subtype_val

private theorem strictInc_smooth : ContMDiff axialModel (𝓡∂ 5) ∞ (strictInc b hA) :=
  smooth_lift_sublevel b hA _ (contMDiff_subtype_val (I:=axialModel) (U:=strictCap b hA) (n:=∞))

private def strictChart (hn : Nonempty (strictCap b hA)) :
    PartialDiffeomorph axialModel (𝓡∂ 5) (strictCap b hA) (AxialTruncation b A hA) 1 := by
  letI := hn
  let e := (strictInc_open b hA).toOpenPartialHomeomorph (strictInc b hA)
  refine { toPartialEquiv := e.toPartialEquiv, open_source := e.open_source, open_target := e.open_target,
           contMDiffOn_toFun := ((strictInc_smooth b hA).of_le (by norm_num)).contMDiffOn,
           contMDiffOn_invFun := ?_ }
  intro x hx
  have hs : ContMDiffAt (𝓡∂ 5) axialModel ∞ e.symm x := by
    apply (ContMDiffAt.subtypeVal_comp_iff (strictCap b hA) _ x).mp
    apply (axialInclusion_smooth b A hA x).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact congrArg Subtype.val (e.right_inv hy)
  exact hs.contMDiffWithinAt.of_le (by norm_num)

private local instance : SigmaCompactSpace (capOpen b) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen realModel (capOpen b).isOpen)

private local instance : MeasurableSpace (AxialPatch b) := borel _
private local instance : BorelSpace (AxialPatch b) := ⟨rfl⟩
private local instance : MeasurableSpace (AxialTruncation b A hA) := borel _
private local instance : BorelSpace (AxialTruncation b A hA) := ⟨rfl⟩
private local instance : MeasurableSpace (strictCap b hA) := borel _
private local instance : BorelSpace (strictCap b hA) := ⟨rfl⟩

def inducedCapMetric (g : SmoothRiemannianMetric axialModel (AxialPatch b)) :=
  g.pullbackOfImmersion (axialInclusion b A hA) (axialInclusion_smooth b A hA)
    (axialInclusion_injective_mfderiv b A hA)

theorem cap_volume_restrict (g : SmoothRiemannianMetric axialModel (AxialPatch b)) :
    Measure.map (axialInclusion b A hA)
      (riemannianVolumeMeasure (I:=𝓡∂ 5) (M:=AxialTruncation b A hA) (inducedCapMetric b hA g)) =
        (riemannianVolumeMeasure (I:=axialModel) (M:=AxialPatch b) g).restrict (strictCap b hA) := by
  classical
  let U := strictCap b hA
  letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen axialModel U.isOpen)
  let q := inducedCapMetric b hA g
  let μ := riemannianVolumeMeasure (I:=𝓡∂ 5) (M:=AxialTruncation b A hA) q
  have face : μ ((𝓡∂ 5).boundary (AxialTruncation b A hA))=0 := riemannianVolumeMeasure_boundary_eq_zero q
  have ae : ∀ᵐ x ∂μ, axialHeight b A x.val<0 := by
    rw [ae_iff]
    convert face using 2
    ext x
    change (¬axialHeight b A x.val<0) ↔ (𝓡∂ 5).IsBoundaryPoint x
    rw [boundary_point_iff]
    change (¬capHeight b x.val.1.val-(A x.val.2).val^2<0) ↔ capHeight b x.val.1.val=(A x.val.2).val^2
    have hx : capHeight b x.val.1.val-(A x.val.2).val^2≤0 := x.property
    constructor <;> intro h <;> linarith
  change Measure.map (axialInclusion b A hA) μ=(riemannianVolumeMeasure (I:=axialModel) (M:=AxialPatch b) g).restrict U
  by_cases hn : Nonempty U
  · let Φ := strictChart b hA hn
    have src : Φ.source=univ := by simp [Φ,strictChart]
    have tgt : Φ.target={x : AxialTruncation b A hA | axialHeight b A x.val<0} := by
      dsimp only [Φ,strictChart]
      rw [_root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      ext x
      exact ⟨fun ⟨y,h⟩ => h ▸ y.property,fun h => ⟨⟨x.val,h⟩,rfl⟩⟩
    have metric : ∀ x∈Φ.source, ∀ v w, (g.restrictOpen U).inner x v w=
        q.inner (Φ x) (mfderiv axialModel (𝓡∂ 5) Φ x v) (mfderiv axialModel (𝓡∂ 5) Φ x w) := by
      intro x _ v w
      have comp := mfderiv_comp x ((axialInclusion_smooth b A hA (Φ x)).mdifferentiableAt (by simp))
        ((strictInc_smooth b hA x).mdifferentiableAt (by simp))
      change mfderiv axialModel axialModel (Subtype.val : U → AxialPatch b) x =
        (mfderiv (𝓡∂ 5) axialModel (axialInclusion b A hA) (Φ x)).comp
          (mfderiv axialModel (𝓡∂ 5) Φ x) at comp
      rw [mfderiv_subtype_val] at comp
      exact congrArg₂ (fun v w => g.inner x.val v w) (congrArg (· v) comp) (congrArg (· w) comp)
    have res : μ.restrict Φ.target=μ := Measure.restrict_eq_self_of_ae_mem (by simpa only [tgt,mem_ofPred_eq] using ae)
    have hv := riemannianVolumeMeasure_partialIsometry (g.restrictOpen U) q Φ metric
    rw [src,Measure.restrict_univ] at hv
    change riemannianVolumeMeasure (I:=axialModel) (M:=U) (g.restrictOpen U)=Measure.map Φ.symm (μ.restrict Φ.target) at hv
    have invm : AEMeasurable Φ.symm (μ.restrict Φ.target) :=
      Φ.contMDiffOn_invFun.continuousOn.aemeasurable Φ.open_target.measurableSet
    rw [res] at hv invm
    have ambient := map_riemannianVolumeMeasure_restrictOpen g U
    rw [hv,AEMeasurable.map_map_of_aemeasurable continuous_subtype_val.measurable.aemeasurable invm] at ambient
    refine Eq.trans ?_ ambient
    apply Measure.map_congr
    filter_upwards [ae] with x hx
    exact (congrArg Subtype.val (Φ.toPartialEquiv.right_inv (by simpa only [tgt,mem_ofPred_eq] using hx))).symm
  · have empty : (U : Set (AxialPatch b))=∅ := by
      ext x
      exact ⟨fun hx => hn ⟨⟨x,hx⟩⟩,fun hx => hx.elim⟩
    have hz : μ=0 := by
      apply Measure.measure_univ_eq_zero.mp
      have allFace : (𝓡∂ 5).boundary (AxialTruncation b A hA)=univ := by
        ext x
        simp only [Set.mem_univ,iff_true]
        apply (boundary_point_iff b A hA x).mpr
        change capHeight b x.val.1.val=(A x.val.2).val^2
        apply le_antisymm (sub_nonpos.mp x.property)
        exact le_of_not_gt (fun h => hn ⟨⟨x.val,sub_neg.mpr h⟩⟩)
      rwa [allFace] at face
    rw [hz,Measure.map_zero,empty,Measure.restrict_empty]

end Ricci5.Kummer.MovingDisk
