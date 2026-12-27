import Ricci5.KummerAxialReference
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The differential of the inclusion of a regular closed sublevel is
injective, including on its boundary. The restricted half-space chart
has the same extended coordinates as its ambient chart. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Topology Manifold
open scoped Manifold ContDiff
namespace Ricci5.Kummer.MovingDisk
open DifferentialGeometry.Topology RealGeometry

theorem sublevel_inclusion_injective {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} [NeZero n] {K : Set M}
    (C : SmoothBoundaryAtlas I n K) (x : K) :
    letI := C.toChartedSpace
    Injective (mfderiv (𝓡∂ n) I (Subtype.val : K → M) x) := by
  letI := C.toChartedSpace
  letI := C.isManifold
  let φ := C.ambientChart x
  have agree : φ ∘ (Subtype.val : K → M) =ᶠ[𝓝 x] extChartAt (𝓡∂ n) x := by
    filter_upwards [(C.chart x).open_source.mem_nhds (C.mem_source x)] with y hy
    change C.ambientChart x y.val=(C.chart x y).val
    exact (OpenPartialHomeomorph.restrictSubtypes_apply _ _ _ _ _ _ _ hy).symm
  have dφ := (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds (C.mem_source x))).mdifferentiableAt (by simp)
  have comp := mfderiv_comp x dφ (C.contMDiff_subtype_val.mdifferentiableAt (by simp) (x:=x))
  have ident := agree.mfderiv_eq (I:=𝓡∂ n) (I':=𝓘(ℝ,EuclideanSpace ℝ (Fin n)))
  rw [mfderiv_extChartAt_self] at ident
  intro v w eqv
  have same := congrArg (fun L : TangentSpace (𝓡∂ n) x →L[ℝ] EuclideanSpace ℝ (Fin n) => L v)
    (comp.symm.trans ident)
  have other := congrArg (fun L : TangentSpace (𝓡∂ n) x →L[ℝ] EuclideanSpace ℝ (Fin n) => L w)
    (comp.symm.trans ident)
  exact same.symm.trans ((congrArg (mfderiv I 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) φ x.val) eqv).trans other)

theorem axialInclusion_injective_mfderiv (b : Tip) (A : Circle → Cut) (hA : SmoothCut A)
    (x : AxialTruncation b A hA) :
    Injective (mfderiv (𝓡∂ 5) axialModel (axialInclusion b A hA) x) :=
  sublevel_inclusion_injective (axialDiskAtlas b hA) x

end Ricci5.Kummer.MovingDisk
