import Ricci5.KummerAxialRadialEquiv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth material coordinates on a cap whose face depends simultaneously
on time and on the circle. At each time they give a boundary-preserving
diffeomorphism from the same compact reference manifold. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry

variable {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace T] [ChartedSpace H T]

abbrev SmoothCutFamily (J : ModelWithCorners ℝ E H) (B : T × Circle → Cut) :=
  ContMDiff (J.prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ (fun p => (B p).val)

abbrev SmoothTimeCut (B : ℝ × Circle → Cut) := SmoothCutFamily 𝓘(ℝ,ℝ) B

theorem SmoothCutFamily.slice {B : T × Circle → Cut} (hb : SmoothCutFamily J B) (t : T) :
    SmoothCut (fun z => B (t,z)) :=
  hb.comp (contMDiff_const.prodMk contMDiff_id)

variable (b : Tip) {A : Circle → Cut} (hA : SmoothCut A) {B : T × Circle → Cut} (hB : SmoothCutFamily J B)

def materialSlice (t : T) :=
  axialRadialEquiv b hA (hB.slice t)

def materialPlacement (p : T × AxialTruncation b A hA) : AxialPatch b :=
  axialInclusion b _ (hB.slice p.1) (materialSlice b hA hB p.1 p.2)

theorem materialPlacement_smooth :
    ContMDiff (J.prod (𝓡∂ 5)) axialModel ∞ (materialPlacement b hA hB) := by
  let z (p : T × AxialTruncation b A hA) := basePoint b A hA p.2
  let y (p : T × AxialTruncation b A hA) := fibrePoint b A hA p.2
  have hz : ContMDiff (J.prod (𝓡∂ 5)) (𝓡 1) ∞ z := (basePoint_smooth b A hA).comp contMDiff_snd
  have hy : ContMDiff (J.prod (𝓡∂ 5)) realModel ∞ y := (fibrePoint_smooth b A hA).comp contMDiff_snd
  have hm (p : T × AxialTruncation b A hA) : y p∈disk b (A (z p)) :=
    (axialDisk_mem b A p.2.val).mp p.2.property
  have u := scale_smooth b (hA.comp hz) (hB.comp (contMDiff_fst.prodMk hz)) hy hm
  let v (p : T × AxialTruncation b A hA) : capOpen b := (materialPlacement b hA hB p).1
  have hv : ContMDiff (J.prod (𝓡∂ 5)) realModel ∞ v := fun p =>
    (ContMDiffAt.subtypeVal_comp_iff (capOpen b) v p).mp (u p)
  exact hv.prodMk hz

theorem materialSlice_boundary (t : T) (x : AxialTruncation b A hA) :
    (𝓡∂ 5).IsBoundaryPoint (materialSlice b hA hB t x) ↔ (𝓡∂ 5).IsBoundaryPoint x := by
  let e := materialSlice b hA hB t
  exact ((e.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).symm

end Ricci5.Kummer.MovingDisk
