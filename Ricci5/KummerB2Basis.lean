import Ricci5.KummerBackgroundFredholm
import Ricci5.KummerB2Intrinsic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A positive definite Gram matrix for four real tangent vectors
gives a basis of the tangent space of the Kummer surface. -/
noncomputable section
open Bundle Manifold
open scoped Manifold Matrix
open DifferentialGeometry
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open RealGeometry

theorem frame_independent {P : Metric} {x : Resolved}
    {b : Fin 4 → TangentSpace realModel x} {A : CoordinateMatrix 4}
    (hp : A.PosDef) (he : ∀ i j, A i j = P.inner x (b i) (b j)) :
    LinearIndependent ℝ b := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz : A *ᵥ c = 0 := by
    funext i
    have h := congrArg (P.inner x (b i)) hc
    rw [map_sum, map_zero] at h
    simp only [map_smul, smul_eq_mul] at h
    simpa only [Matrix.mulVec, dotProduct, he, mul_comm, Pi.zero_apply] using h
  have h : A⁻¹ *ᵥ (A *ᵥ c) = A⁻¹ *ᵥ (0 : Fin 4 → ℝ) := congrArg (fun v => A⁻¹ *ᵥ v) hz
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact fun i => congrFun h i

theorem frame_span {P : Metric} {x : Resolved}
    {b : Fin 4 → TangentSpace realModel x} {A : CoordinateMatrix 4}
    (hp : A.PosDef) (he : ∀ i j, A i j = P.inner x (b i) (b j)) :
    Submodule.span ℝ (Set.range b) = ⊤ := by
  have li := frame_independent (b:=b) hp he
  apply li.span_eq_top_of_card_eq_finrank
  change Fintype.card (Fin 4) = Module.finrank ℝ R4
  simp [R4]

end Ricci5.Kummer.AxialGauge.Intrinsic
