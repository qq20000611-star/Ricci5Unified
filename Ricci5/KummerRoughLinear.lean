import Ricci5.KummerBackgroundFredholm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The intrinsic Laplacian as a real linear map. Formal symmetry on
the closed surface determines its action against all smooth test forms. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
namespace Ricci5.Kummer.RealGeometry
open Ricci5.TensorPoisson
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp [R4]⟩
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

local notation "L" => SmoothCcTensor.toL2

theorem rough_symmetric (P : BackgroundScale) (u v : Covector P) :
    ⟪L u,L (rough P v)⟫_ℝ = ⟪L (rough P u),L v⟫_ℝ :=
  self_adjoint (smoothMetric P) 1 u v

private theorem tested_ext (P : BackgroundScale) (u v : Covector P)
    (h : ∀ w : Covector P, ⟪L w,L u⟫_ℝ = ⟪L w,L v⟫_ℝ) : u = v := by
  apply SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
  have e := h (u-v)
  rw [map_sub] at e
  have norm : ⟪L u - L v,L u - L v⟫_ℝ = 0 := by rw [inner_sub_right,e,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp norm)

def roughLinear (P : BackgroundScale) : Covector P →ₗ[ℝ] Covector P where
  toFun := rough P
  map_add' u v := by
    apply tested_ext P
    intro w
    rw [rough_symmetric,map_add,map_add,inner_add_right,inner_add_right,
      rough_symmetric,rough_symmetric]
  map_smul' c u := by
    apply tested_ext P
    intro w
    change ⟪L w,L (rough P (c • u))⟫_ℝ = ⟪L w,L (c • rough P u)⟫_ℝ
    rw [rough_symmetric,map_smul,map_smul,inner_smul_right,inner_smul_right,rough_symmetric]

@[simp] theorem roughLinear_apply (P : BackgroundScale) (v : Covector P) :
    roughLinear P v = rough P v := rfl

/-- The inverse is a linear equivalence on smooth sections. This packaging
does not require completing them in a weighted Hölder norm. -/
def solutionOperator (P : BackgroundScale) (h : ∀ f : Covector P, ∃! u : Covector P, rough P u=f) :
    Covector P ≃ₗ[ℝ] Covector P :=
  (LinearEquiv.ofBijective (roughLinear P) (by
    constructor
    · intro u v e
      exact (h (rough P v)).unique e rfl
    · intro f
      exact (h f).exists)).symm

theorem solutionOperator_right (P : BackgroundScale) (h) (f : Covector P) :
    rough P (solutionOperator P h f) = f := (solutionOperator P h).symm_apply_apply f

theorem solutionOperator_left (P : BackgroundScale) (h) (u : Covector P) :
    solutionOperator P h (rough P u) = u := (solutionOperator P h).apply_symm_apply u

theorem solutionOperator_symmetric (P : BackgroundScale) (h) (f g : Covector P) :
    ⟪L f,L (solutionOperator P h g)⟫_ℝ = ⟪L (solutionOperator P h f),L g⟫_ℝ := by
  have e := rough_symmetric P (solutionOperator P h f) (solutionOperator P h g)
  rw [solutionOperator_right,solutionOperator_right] at e
  exact e.symm

end Ricci5.Kummer.RealGeometry
