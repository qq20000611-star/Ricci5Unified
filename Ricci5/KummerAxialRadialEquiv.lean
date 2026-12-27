import Ricci5.KummerAxialReference
import Ricci5.KummerSmoothRadiusTransport

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth identification of two circle-dependent sublevel domains in
the actual Kummer resolution. The map and its inverse respect the boundary. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter
open scoped Manifold ContDiff
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry DifferentialGeometry.Topology

theorem smooth_lift_sublevel
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (b : Tip) {A : Circle → Cut} (hA : SmoothCut A)
    (f : X → AxialTruncation b A hA)
    (hf : ContMDiff I axialModel ∞ (axialInclusion b A hA ∘ f)) : ContMDiff I (𝓡∂ 5) ∞ f := by
  let C := axialDiskAtlas b hA
  intro x
  let p := f x
  rw [contMDiffAt_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ((hf x).continuousAt),?_⟩
  have hit := C.mem_source p
  have atp := (C.ambientChart p).contMDiffOn_toFun.contMDiffAt ((C.ambientChart p).open_source.mem_nhds hit)
  apply (atp.comp x (hf x)).congr_of_eventuallyEq
  filter_upwards [(hf x).continuousAt.preimage_mem_nhds ((C.ambientChart p).open_source.mem_nhds hit)] with y hy
  change (C.chart p (f y)).val=C.ambientChart p (f y).val
  exact OpenPartialHomeomorph.restrictSubtypes_apply _ _ _ _ _ _ _ hy

def radialImage (b : Tip) {A B : Circle → Cut} (hA : SmoothCut A) (hB : SmoothCut B)
    (x : AxialTruncation b A hA) : AxialTruncation b B hB := by
  let z := basePoint b A hA x
  have hm : fibrePoint b A hA x∈disk b (A z) := (axialDisk_mem b A x.val).mp x.property
  let y := scale b (A z) (B z) ⟨_,hm⟩
  let v : AxialPatch b := (⟨y.val,(disk_iff_capHeight b (B z) _).mp y.property |>.1⟩,z)
  exact ⟨v,(axialDisk_mem b B v).mpr y.property⟩

theorem radialImage_smooth (b : Tip) {A B : Circle → Cut} (hA : SmoothCut A) (hB : SmoothCut B) :
    ContMDiff (𝓡∂ 5) (𝓡∂ 5) ∞ (radialImage b hA hB) := by
  apply smooth_lift_sublevel b hB
  let z := basePoint b A hA
  have hz := basePoint_smooth b A hA
  have hm (x : AxialTruncation b A hA) : fibrePoint b A hA x∈disk b (A (z x)) :=
    (axialDisk_mem b A x.val).mp x.property
  have u := scale_smooth b (hA.comp hz) (hB.comp hz) (fibrePoint_smooth b A hA) hm
  let v (x : AxialTruncation b A hA) : capOpen b := (radialImage b hA hB x).val.1
  have vlo : ContMDiff (𝓡∂ 5) realModel ∞ v := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff (capOpen b) v x).mp (u x)
  exact vlo.prodMk hz

theorem radialImage_inverse (b : Tip) {A B : Circle → Cut} (hA : SmoothCut A) (hB : SmoothCut B)
    (x : AxialTruncation b A hA) : radialImage b hB hA (radialImage b hA hB x)=x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    let z := basePoint b A hA x
    let p : disk b (A z) := ⟨fibrePoint b A hA x,(axialDisk_mem b A x.val).mp x.property⟩
    exact congrArg (fun v : disk b (A z) => (v.val : Resolved)) (scale_inverse b (A z) (B z) p)
  · rfl

def axialRadialEquiv (b : Tip) {A B : Circle → Cut} (hA : SmoothCut A) (hB : SmoothCut B) :
    Diffeomorph (𝓡∂ 5) (𝓡∂ 5) (AxialTruncation b A hA) (AxialTruncation b B hB) ∞ where
  toFun := radialImage b hA hB
  invFun := radialImage b hB hA
  left_inv := radialImage_inverse b hA hB
  right_inv := radialImage_inverse b hB hA
  contMDiff_toFun := radialImage_smooth b hA hB
  contMDiff_invFun := radialImage_smooth b hB hA

end Ricci5.Kummer.MovingDisk
