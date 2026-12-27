import Ricci5.KummerB2Intrinsic
import Ricci5.KummerWriteForm
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Prescribing smooth covectors at one or two points of the K3 surface -/
noncomputable section
open Bundle Manifold Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor.Multilinear
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open Metric (ball)
variable [FlatShape] {Ω ι : Type*} {ref : Metric}

def atPoint (ref : Metric) (y : Resolved) :
    Section ref →ₗ[ℝ] TensorRSSpace 0 1 realModel y where
  toFun v := v.toSection y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem point_ext (x : Resolved) {S T : Section ref}
    (h : readReal S x = readReal T x) : atPoint ref x S = atPoint ref x T := by
  apply tensorRSSpace_ext 0 1 x
  intro a
  rw [scalar_expand x a,map_smul,map_smul]
  congr 1
  apply tensor0SSpace_ext 1 x
  intro v
  have eq : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [eq]
  exact DFunLike.congr_fun h (v 0)

theorem read_congr (x : Resolved) {S T : Section ref}
    (h : atPoint ref x S = atPoint ref x T) : readReal S x = readReal T x := by
  unfold readReal
  rw [show S.toSection x = T.toSection x from h]

theorem realize_linear (ref : Metric) (x : Resolved) (L : TangentSpace realModel x →ₗ[ℝ] ℝ) :
    ∃ S : Section ref, (readReal S x).toLinearMap = L := by
  let a : TensorRSSpace 0 1 realModel x :=
    TensorRSSpace.ofCLM <| LinearMap.toContinuousLinearMap
      { toFun := fun t : Tensor0SSpace 0 realModel x =>
          t 0 • dualToCotangent (I:=realModel) L
        map_add' := by intro u v; simp [add_smul]
        map_smul' := by intro c u; simp [smul_smul] }
  obtain ⟨v,hv⟩ := ContMDiffSection.exists_eq_at (I := realModel) (n := (⊤ : ℕ∞))
    (F := TensorRSModel 0 1 ℝ R4) (V := fun y : Resolved => TensorRSSpace 0 1 realModel y) x a
  let S : Section ref := ⟨v,HasCompactSupport.of_compactSpace _⟩
  refine ⟨S, LinearMap.ext fun w => ?_⟩
  change readReal S x w = _
  unfold readReal
  rw [show S.toSection x = a from hv]
  exact one_mul (L w)

theorem pair_extension {x y : Resolved} (h : x ≠ y) (u v : Section ref) :
    ∃ w : Section ref, atPoint ref x w = atPoint ref x u ∧
      atPoint ref y w = atPoint ref y v := by
  obtain ⟨f,hf,_,hx,hy⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    realModel (n:=(⊤ : ℕ∞)) (isClosed_singleton (x:=x)) (isClosed_singleton (x:=y))
    (disjoint_singleton.mpr h)
  let q : Section ref := ⟨⟨f • (v-u).toSection, hf.smul_section (v-u).toSection.contMDiff⟩,
    HasCompactSupport.of_compactSpace _⟩
  have e z : atPoint ref z q = f z • atPoint ref z (v-u) := rfl
  refine ⟨u+q,?_,?_⟩
  · rw [map_add,e,(hx x).mp rfl,zero_smul,add_zero]
  · rw [map_add,e,(hy y).mp rfl,one_smul,map_sub,add_sub_cancel]

end Ricci5.Kummer.AxialGauge.Intrinsic

