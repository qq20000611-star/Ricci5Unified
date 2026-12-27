import Ricci5.KummerBackgroundFredholm
import Ricci5.KummerB2Intrinsic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The intrinsic Laplacian as a real linear map. Formal symmetry on
the closed surface determines its action against all smooth test forms. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry
open Ricci5.TensorPoisson
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

section
local notation "L" => SmoothCcTensor.toL2

theorem rough_symmetric (P : Metric) (u v : Section P) :
    ⟪L u,L (lap P v)⟫_ℝ = ⟪L (lap P u),L v⟫_ℝ :=
  self_adjoint P 1 u v

private theorem tested_ext (P : Metric) (u v : Section P)
    (h : ∀ w : Section P, ⟪L w,L u⟫_ℝ = ⟪L w,L v⟫_ℝ) : u = v := by
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
  have e := h (u-v)
  rw [map_sub] at e
  have norm : ⟪L u - L v,L u - L v⟫_ℝ = 0 := by rw [inner_sub_right,e,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp norm)

def roughLinear (P : Metric) : Section P →ₗ[ℝ] Section P where
  toFun := lap P
  map_add' u v := by
    apply tested_ext P
    intro w
    rw [rough_symmetric,map_add,map_add,inner_add_right,inner_add_right,
      rough_symmetric,rough_symmetric]
  map_smul' c u := by
    apply tested_ext P
    intro w
    change ⟪L w,L (lap P (c • u))⟫_ℝ = ⟪L w,L (c • lap P u)⟫_ℝ
    rw [rough_symmetric,map_smul,map_smul,inner_smul_right,inner_smul_right,rough_symmetric]

@[simp] theorem roughLinear_apply (P : Metric) (v : Section P) :
    roughLinear P v = lap P v := rfl

end
open FibreWeight
variable {P : Metric}
theorem readForm_sub (u v : Section P) : readForm (u-v) = readForm u - readForm v := by
  funext x
  let L (w : Section P) : StrongDual ℝ (SurfaceTangent x) :=
    (readReal w x).comp (complexTangent x).symm.toContinuousLinearMap
  have sub : L (u-v) = L u - L v := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  change StrongDual.extendRCLikeL (𝕜:=ℂ) (L (u-v)) = _
  rw [sub,map_sub]
  rfl

theorem readForm_smul (t : ℝ) (u : Section P) : readForm (t • u) = t • readForm u := by
  funext x
  let L (w : Section P) : StrongDual ℝ (SurfaceTangent x) :=
    (readReal w x).comp (complexTangent x).symm.toContinuousLinearMap
  have smul : L (t • u) = t • L u := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  change StrongDual.extendRCLikeL (𝕜:=ℂ) (L (t • u)) = _
  rw [smul,map_smul]
  rfl

theorem readForm_add (u v : Section P) : readForm (u+v) = readForm u + readForm v := by
  funext y
  apply ContinuousLinearMap.ext
  intro w
  have h := congrArg (fun t : OneForm => t y w) (readForm_sub (u+v) v)
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

def form (P : Metric) : Section P →ₗ[ℝ] OneForm where
  toFun := readForm
  map_add' := readForm_add
  map_smul' := readForm_smul

/-- Changing the metric used to index the smooth sections leaves the
underlying compactly supported covector entirely unchanged. -/
def reindex (P Q : Metric) : Section P ≃ₗ[ℝ] Section Q where
  toFun t := ⟨t.toSection,t.hasCompactSupport⟩
  invFun t := ⟨t.toSection,t.hasCompactSupport⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reindex_read (P Q : Metric) (v : Section P) :
    form Q (reindex P Q v) = form P v := rfl

end Ricci5.Kummer.AxialGauge.Intrinsic
