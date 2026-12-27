import Ricci5.FlatCapOrbit
import Ricci5.LocalizedCapGram

/-! Three diagonal multipliers for all sixteen caps, including changes of period basis. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Operator
namespace Ricci5.PeriodMoments

theorem inverse_scaled {A : PeriodMatrix} {c : ℝ} (hc : c ≠ 0) (ha : A.det ≠ 0) :
    (c • A).det ≠ 0 ∧ (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine ⟨by simp [hc,ha], Matrix.inv_eq_right_inv ?_⟩
  simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hc,
    A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha)]

theorem multipliers_scaled {A : PeriodMatrix} {c : ℝ} (hc : c ≠ 0) (ha : A.det ≠ 0) (b : Coeff) :
    multipliers (c • A) (c • b) = multipliers A b := by
  simp [multipliers,(inverse_scaled hc ha).2,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,hc]

theorem inverse_in_period_frames {A U V : PeriodMatrix} (ha : A.det ≠ 0)
    (hu : U.det ≠ 0) (hv : V.det ≠ 0) :
    (U*A*V.transpose).det ≠ 0 ∧
    ‖(U*A*V.transpose)⁻¹‖ ≤ ‖V.transpose⁻¹‖*‖A⁻¹‖*‖U⁻¹‖ := by
  refine ⟨by simp [Matrix.det_mul,ha,hu,hv], ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
end Ricci5.PeriodMoments

namespace Ricci5.Kummer
open PeriodMoments
open EguchiHanson.PeriodForm

/-- The restrictions of the three global fields to the prototypes and their transport.
Only the insertions are required to vanish in the exterior. -/
structure DiagonalFields {X : Type*} [MeasurableSpace X] {μ : Measure X} (C : CapOrbit μ)
    (H E : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  test : Fin 3 → Lp E 2 μ
  insert : Fin 3 → Lp E 2 μ
  localTest : Fin 3 → Lp H 2 (μ.restrict C.prototype)
  localInsert : Fin 3 → Lp H 2 (μ.restrict C.prototype)
  frame : Tip → X → H →ₗᵢ[ℝ] E
  test_transport : ∀ i, C.Transported frame (test i) (localTest i)
  insert_transport : ∀ j, C.Transported frame (insert j) (localInsert j)
  supported : ∀ j, C.Supported (insert j)

namespace DiagonalFields
variable {X H E : Type*} [MeasurableSpace X] {μ : Measure X} {C : CapOrbit μ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : DiagonalFields C H E)

theorem global_matrix : pairingMatrix P.test P.insert = (16:ℝ) • pairingMatrix P.localTest P.localInsert :=
  C.gram_copies P.frame _ _ _ _ P.test_transport P.insert_transport P.supported

theorem global_inverse {K : ℝ} (ha : (pairingMatrix P.localTest P.localInsert).det ≠ 0)
    (hb : ‖(pairingMatrix P.localTest P.localInsert)⁻¹‖ ≤ K) :
    (pairingMatrix P.test P.insert).det ≠ 0 ∧ ‖(pairingMatrix P.test P.insert)⁻¹‖ ≤ K/16 := by
  rw [P.global_matrix]
  obtain ⟨hd,hi⟩ := inverse_scaled (by norm_num : (16:ℝ) ≠ 0) ha
  refine ⟨hd, ?_⟩
  rw [hi,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (16:ℝ)⁻¹)]
  linarith

theorem same_multipliers (f : Lp E 2 μ) (f₀ : Lp H 2 (μ.restrict C.prototype))
    (ht : C.Transported P.frame f f₀) (hs : C.Supported f)
    (ha : (pairingMatrix P.localTest P.localInsert).det ≠ 0) :
    multipliers (pairingMatrix P.test P.insert) (testMap P.test f) =
      multipliers (pairingMatrix P.localTest P.localInsert) (testMap P.localTest f₀) := by
  rw [P.global_matrix,C.test_copies P.frame _ _ _ _ P.test_transport ht hs]
  exact multipliers_scaled (by norm_num) ha _

/-- A test and insertion related by a common nonnegative cutoff. Only three L²
errors on the prototype annulus are needed. -/
theorem shell_inverse {a : ℝ} (ha : 0 < a) {S : Set X} (hS : MeasurableSet S)
    (J : RadialSpace a →ₗᵢ[ℝ] Lp H 2 (μ.restrict C.prototype))
    (err : ∀ i, ‖localize hS (P.localTest i)-J (shellReference ha i)‖ ≤ Real.sqrt shellMass/6)
    {χ : X → ℝ} (hn : 0 ≤ᵐ[μ.restrict C.prototype] χ) (hone : ∀ x ∈ S, χ x=1)
    (hm : ∀ i, ⇑(P.localInsert i) =ᵐ[μ.restrict C.prototype] fun x => χ x • P.localTest i x) :
    (pairingMatrix P.test P.insert).det ≠ 0 ∧ ‖(pairingMatrix P.test P.insert)⁻¹‖ ≤ 12/(16*shellMass) := by
  obtain ⟨hd,hb⟩ := EguchiHanson.PeriodForm.shell_inverse ha hS J P.localTest P.localInsert err hn hone hm
  simpa only [div_div, mul_comm shellMass (16:ℝ)] using P.global_inverse hd hb

theorem projected_in_frames {K : ℝ} (ha : (pairingMatrix P.test P.insert).det ≠ 0)
    (hb : ‖(pairingMatrix P.test P.insert)⁻¹‖ ≤ K)
    (U V : PeriodMatrix) (hu : U.det ≠ 0) (hv : V.det ≠ 0) (f : Lp E 2 μ) :
    let q := recombine U P.test
    let m := recombine V P.insert
    let b := testMap q f
    let coeff := multipliers (pairingMatrix q m) b
    testMap q (projected q m f) = 0 ∧
    ‖coeff‖ ≤ (‖V.transpose⁻¹‖*K*‖U⁻¹‖)*‖b‖ ∧
    ∀ v : Coeff, testMap q (f+synthesize m v) = 0 → v=coeff := by
  dsimp only
  have hh := inverse_in_period_frames ha hu hv
  rw [← pairingMatrix_recombine U V P.test P.insert] at hh
  refine ⟨test_projected hh.1 f, (multipliers_norm _ _).trans ?_, fun _ h => multipliers_unique hh.1 f h⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact hh.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (norm_nonneg _))

/-- The three global residual coefficients vanish when the phase equation closes. -/
theorem eliminate_in_frames (hd : (pairingMatrix P.test P.insert).det ≠ 0)
    (U V : PeriodMatrix) (hu : U.det ≠ 0) (hv : V.det ≠ 0)
    {B : Type*} [AddGroup B] (D : B → Coeff) {ξ η : B} {F Λ : Coeff} {res : Lp E 2 μ}
    (hres : res = synthesize (recombine V P.insert) Λ)
    (htest : testMap (recombine U P.test) res = D (ξ+η)-F)
    (hzero : η=0) (hphase : D ξ=F) : Λ=0 ∧ res=0 := by
  apply eliminate (recombine U P.test) (recombine V P.insert) _ D hres htest hzero hphase
  rw [pairingMatrix_recombine]
  exact (inverse_in_period_frames hd hu hv).1

end DiagonalFields
end Ricci5.Kummer
