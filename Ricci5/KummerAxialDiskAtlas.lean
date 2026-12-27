import Ricci5.KummerDiskRegularValue
import DifferentialGeometry.Topology.Manifold.OpenSubtype
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RegularSublevelAtlas
import Mathlib.Geometry.Manifold.Instances.Sphere

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The axial cap with any smooth positive circle-dependent cutoff is a genuine
compact five-manifold with lateral boundary. Its boundary is the prescribed
level even where the radius has a critical point in the circle coordinate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry
open DifferentialGeometry.Topology

abbrev axialModel := realModel.prod (𝓡 1)
abbrev AxialPatch (b : Tip) := (capOpen b) × Circle

def patchHeight (b : Tip) (y : capOpen b) := capHeight b y.val

theorem patchHeight_smooth (b : Tip) : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (patchHeight b) :=
  fun y => contMDiffAt_subtype_iff.mpr (capHeight_smoothAt b y.property)

theorem patchHeight_regular (b : Tip) (A : Cut) {y : capOpen b}
    (h : patchHeight b y=A.val^2) : mfderiv realModel 𝓘(ℝ,ℝ) (patchHeight b) y≠0 := by
  have di := (contMDiff_subtype_val (I:=realModel) (U:=capOpen b) (n:=∞)).mdifferentiableAt (by simp) (x:=y)
  change mfderiv realModel 𝓘(ℝ,ℝ) (capHeight b ∘ Subtype.val) y≠0
  rw [mfderiv_comp y ((capHeight_smoothAt b y.property).mdifferentiableAt (by simp)) di,
    DifferentialGeometry.mfderiv_subtype_val (I:=realModel)]
  exact fun hz => (capHeight_regular b A y.property h) (ContinuousLinearMap.ext (fun v => congrArg (fun L => L v) (show (fun v : R4 => (mfderiv realModel 𝓘(ℝ,ℝ) (capHeight b) y.val) v) = fun _ => 0 from congrArg DFunLike.coe hz)))

def axialHeight (b : Tip) (A : Circle → Cut) (x : AxialPatch b) := patchHeight b x.1-(A x.2).val^2
def axialDisk (b : Tip) (A : Circle → Cut) : Set (AxialPatch b) := {x | axialHeight b A x≤0}

theorem axialDisk_mem (b : Tip) (A : Circle → Cut) (x : AxialPatch b) :
    x∈axialDisk b A ↔ (x.1:Resolved)∈disk b (A x.2) := by
  rw [disk_iff_capHeight]
  exact ⟨fun h => ⟨x.1.property,sub_nonpos.mp h⟩,fun h => sub_nonpos.mpr h.2⟩

theorem axialHeight_smooth (b : Tip) {A : Circle → Cut}
    (hA : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun z => (A z).val)) :
    ContMDiff axialModel 𝓘(ℝ,ℝ) ∞ (axialHeight b A) :=
  ((patchHeight_smooth b).comp contMDiff_fst).sub ((hA.comp contMDiff_snd).pow 2)

theorem axialHeight_regular (b : Tip) {A : Circle → Cut}
    (hA : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun z => (A z).val))
    (x : AxialPatch b) (level : axialHeight b A x=0) :
    mfderiv axialModel 𝓘(ℝ,ℝ) (axialHeight b A) x≠0 := by
  let slice (y : capOpen b) : AxialPatch b := (y,x.2)
  have ds : ContMDiff realModel axialModel ∞ slice := contMDiff_id.prodMk contMDiff_const
  have hd := mfderiv_comp x.1 ((axialHeight_smooth b hA).mdifferentiableAt (by simp) (x:=x))
    (ds.mdifferentiableAt (by simp) (x:=x.1))
  have e : axialHeight b A ∘ slice = patchHeight b - fun _ => (A x.2).val^2 := rfl
  intro trivial
  change mfderiv realModel 𝓘(ℝ,ℝ) (axialHeight b A ∘ slice) x.1 =
    (mfderiv axialModel 𝓘(ℝ,ℝ) (axialHeight b A) x).comp (mfderiv realModel axialModel slice x.1) at hd
  rw [trivial,ContinuousLinearMap.zero_comp,e,mfderiv_sub ((patchHeight_smooth b).mdifferentiableAt (by simp)) mdifferentiableAt_const,
    mfderiv_const] at hd
  exact patchHeight_regular b (A x.2) (sub_eq_zero.mp level) (by simpa only [sub_zero] using hd)

private theorem cap_closed_compact (b : Tip) (A : Cut) :
    IsCompact {y : capOpen b | patchHeight b y≤A.val^2} := by
  rw [Subtype.isCompact_iff]
  have E : Subtype.val '' {y : capOpen b | patchHeight b y≤A.val^2} = disk b A := by
    ext y
    rw [disk_iff_capHeight]
    constructor
    · rintro ⟨u,hu,rfl⟩; exact ⟨u.property,hu⟩
    · rintro ⟨hy,hs⟩; exact ⟨⟨y,hy⟩,hs,rfl⟩
  rw [E]; exact disk_isCompact b A

theorem axialDisk_compact (b : Tip) {A : Circle → Cut}
    (hA : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun z => (A z).val)) : IsCompact (axialDisk b A) := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hA.continuous.continuousOn
  have bounded : axialDisk b A ⊆ {y : capOpen b | patchHeight b y≤(A z).val^2} ×ˢ (univ : Set Circle) := by
    intro x hx
    exact ⟨(sub_nonpos.mp hx).trans ((sq_le_sq₀ (A x.2).property.1.le (A z).property.1.le).2 (hz (mem_univ _))), mem_univ _⟩
  exact ((cap_closed_compact b (A z)).prod isCompact_univ).of_isClosed_subset
    (isClosed_le (axialHeight_smooth b hA).continuous continuous_const) bounded

private theorem axial_dimension : Module.finrank ℝ (R4 × EuclideanSpace ℝ (Fin 1))=4+1 := by
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]

def axialDiskAtlas (b : Tip) {A : Circle → Cut}
    (hA : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun z => (A z).val)) :
    SmoothBoundaryAtlas axialModel 5 (axialDisk b A) :=
  SmoothBoundaryAtlas.regularSublevel axialModel axial_dimension (axialHeight_smooth b hA) 0 (axialHeight_regular b hA)

theorem axial_boundary_iff (b : Tip) {A : Circle → Cut}
    (hA : ContMDiff (𝓡 1) 𝓘(ℝ,ℝ) ∞ (fun z => (A z).val)) (x : axialDisk b A) :
    letI := (axialDiskAtlas b hA).toChartedSpace
    (𝓡∂ 5).IsBoundaryPoint x ↔ capHeight b x.val.1.val=(A x.val.2).val^2 := by
  exact (SmoothBoundaryAtlas.regularSublevel_isBoundaryPoint_iff axialModel axial_dimension
    (axialHeight_smooth b hA) 0 (axialHeight_regular b hA) x).trans sub_eq_zero

end Ricci5.Kummer.MovingDisk
