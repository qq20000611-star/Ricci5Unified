import Ricci5.KummerCapVolumeRestriction
import Ricci5.KummerReferenceMoments
import DifferentialGeometry.Geometry.Measure.ProductMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A physical reference volume on the compact cap. Its conditional
fibre integrals can be computed on the four-dimensional resolved disk
with a smooth positive volume ratio, including for a nonproduct metric. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function MeasureTheory Topology
open scoped ContDiff Manifold ENNReal NNReal
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel _
private local instance : BorelSpace Resolved := ⟨rfl⟩
private local instance : MeasurableSpace Circle := borel _
private local instance : BorelSpace Circle := ⟨rfl⟩
private local instance (b : Tip) : MeasurableSpace (capOpen b) := borel _
private local instance (b : Tip) : BorelSpace (capOpen b) := ⟨rfl⟩
private local instance (b : Tip) : SigmaCompactSpace (capOpen b) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen realModel (capOpen b).isOpen)

private abbrev Cap (b : Tip) (a : Cut) := AxialTruncation b (fun _ => a) (smoothConstant a)
private local instance (b : Tip) (a : Cut) : MeasurableSpace (Cap b a) := borel _
private local instance (b : Tip) (a : Cut) : BorelSpace (Cap b a) := ⟨rfl⟩

def strictDisk (b : Tip) (a : Cut) : TopologicalSpace.Opens (capOpen b) :=
  ⟨{x | patchHeight b x<a.val^2},isOpen_lt (patchHeight_smooth b).continuous continuous_const⟩
private local instance (b : Tip) (a : Cut) : SigmaCompactSpace (strictDisk b a) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen realModel (strictDisk b a).isOpen)
private local instance (b : Tip) (a : Cut) : MeasurableSpace (strictDisk b a) := borel _
private local instance (b : Tip) (a : Cut) : BorelSpace (strictDisk b a) := ⟨rfl⟩

private def diskAmbient (b : Tip) (a : Cut) (x : disk b a) : capOpen b :=
  ⟨x.val,((disk_iff_capHeight b a x.val).mp x.property).1⟩
private def strictDiskInc (b : Tip) (a : Cut) (x : strictDisk b a) : disk b a :=
  ⟨x.val.val,(disk_iff_capHeight b a x.val.val).mpr ⟨x.val.property,le_of_lt (show patchHeight b x.val<a.val^2 from x.property)⟩⟩

def diskVolume (b : Tip) (a : Cut) (g : SmoothRiemannianMetric realModel (capOpen b)) : Measure (disk b a) :=
  Measure.map (strictDiskInc b a) (riemannianVolumeMeasure (I:=realModel) (M:=strictDisk b a) (g.restrictOpen (strictDisk b a)))

private theorem diskAmbient_continuous (b : Tip) (a : Cut) : Continuous (diskAmbient b a) :=
  continuous_subtype_val.subtype_mk _
private theorem strictDiskInc_continuous (b : Tip) (a : Cut) : Continuous (strictDiskInc b a) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

instance diskVolume_sFinite (b : Tip) (a : Cut) (g : SmoothRiemannianMetric realModel (capOpen b)) : SFinite (diskVolume b a g) := by
  letI := riemannianVolumeMeasure_sigmaFinite (I:=realModel) (M:=strictDisk b a) (g.restrictOpen (strictDisk b a))
  unfold diskVolume
  infer_instance

theorem map_diskVolume (b : Tip) (a : Cut) (g : SmoothRiemannianMetric realModel (capOpen b)) :
    Measure.map (diskAmbient b a) (diskVolume b a g)=
      (riemannianVolumeMeasure (I:=realModel) (M:=capOpen b) g).restrict (strictDisk b a) := by
  rw [diskVolume,Measure.map_map (diskAmbient_continuous b a).measurable (strictDiskInc_continuous b a).measurable]
  exact map_riemannianVolumeMeasure_restrictOpen g (strictDisk b a)

private theorem map_restrict_cast {X Y : Type*} [MeasurableSpace X] {m n : MeasurableSpace Y}
    (hm : m=n) (f : X → Y) (σ : Measure X) (s : Set Y) (μ : @Measure Y m)
    (h : @Measure.map X Y _ n f σ = @Measure.restrict Y n (cast (congrArg (@Measure Y) hm) μ) s) :
    @Measure.map X Y _ m f σ = @Measure.restrict Y m μ s := by subst n; exact h

theorem product_cap_volume (b : Tip) (a : Cut) (g : SmoothRiemannianMetric realModel (capOpen b))
    (k : SmoothRiemannianMetric (𝓡 1) Circle) :
    riemannianVolumeMeasure (I:=𝓡∂ 5) (M:=Cap b a) (inducedCapMetric b (smoothConstant a) (g.prod k)) =
      referenceProductMeasure b a (riemannianVolumeMeasure (I:=𝓡 1) (M:=Circle) k) (diskVolume b a g) := by
  let i := axialInclusion b (fun _ => a) (smoothConstant a)
  let μ := riemannianVolumeMeasure (I:=realModel) (M:=capOpen b) g
  let ν := riemannianVolumeMeasure (I:=𝓡 1) (M:=Circle) k
  letI : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite (I:=realModel) (M:=capOpen b) g
  letI : SigmaFinite ν := riemannianVolumeMeasure_sigmaFinite (I:=𝓡 1) (M:=Circle) k
  let S := strictDisk b a
  let U := strictCap b (smoothConstant a)
  let σ := riemannianVolumeMeasure (I:=𝓡∂ 5) (M:=Cap b a) (inducedCapMetric b (smoothConstant a) (g.prod k))
  have source := cap_volume_restrict b (smoothConstant a) (g.prod k)
  rw [riemannianVolumeMeasure_prod] at source
  have iμ : Measure.map i σ=(μ.prod ν).restrict U := map_restrict_cast BorelSpace.measurable_eq i σ _ _ source
  have region : (U : Set (AxialPatch b))=(S : Set (capOpen b)) ×ˢ univ := by
    ext y
    change (patchHeight b y.1-a.val^2<0) ↔ patchHeight b y.1<a.val^2 ∧ y.2∈(univ : Set Circle)
    simp
  rw [region,←Measure.prod_restrict,Measure.restrict_univ] at iμ
  have ci : Continuous i := (axialInclusion_smooth b _ (smoothConstant a)).continuous
  have emb : MeasurableEmbedding i := (ci.isClosedEmbedding (show Injective i from Subtype.val_injective)).measurableEmbedding
  apply emb.map_injective
  rw [iμ,referenceProductMeasure,Measure.map_map ci.measurable (referenceProduct b a).symm.continuous.measurable]
  let j := diskAmbient b a
  have hm : Measurable j := (diskAmbient_continuous b a).measurable
  have shape : i ∘ (referenceProduct b a).symm = Prod.map j (id : Circle → Circle) ∘ Prod.swap := rfl
  rw [shape,←Measure.map_map (hm.prodMap measurable_id) measurable_swap,Measure.prod_swap,
    ←Measure.map_prod_map _ _ hm measurable_id,Measure.map_id,map_diskVolume]

end Ricci5.Kummer.MovingDisk
