import Ricci5.KummerExactEnergyCauchy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! No loss in the Euclidean row norm from undoing the period normalizer.
The intersection form is the identity minus a sum of rank-one squares. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

theorem intersection_quadratic_le (p : Labels) (v : Period) :
    v ⬝ᵥ (intersection p *ᵥ v) ≤ v ⬝ᵥ v := by
  have e : intersection p = (1:Mat) - (1/2:ℝ) • ∑ b, vecMulVec (p b) (p b) := by
    ext i j
    simp only [intersection,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,
      vecMulVec_apply,smul_eq_mul]
    ring
  rw [e,Matrix.sub_mulVec,one_mulVec,Matrix.smul_mulVec,Matrix.sum_mulVec,
    dotProduct_sub,dotProduct_smul,dotProduct_sum,smul_eq_mul]
  apply sub_le_self
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro b _
  have r : vecMulVec (p b) (p b) *ᵥ v = (p b ⬝ᵥ v) • p b := by
    funext i
    simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [r,dotProduct_smul,smul_eq_mul,dotProduct_comm v]
  exact mul_self_nonneg _

theorem normalizer_inverse_square {A G : Mat} (hn : A * G * Aᵀ = 1) :
    A⁻¹ * A⁻¹ᵀ = G := by
  have r : A * (G * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans hn
  have l : A⁻¹ * A = 1 := by
    rw [Matrix.inv_eq_right_inv r]
    exact mul_eq_one_comm.mp r
  rw [Matrix.transpose_nonsing_inv,Matrix.inv_eq_left_inv hn,←mul_assoc,l,one_mul]

theorem normalizer_inverse_nonexpansive {p : Labels} {A : Mat}
    (hn : A * intersection p * Aᵀ = 1) (v : Period) :
    (A⁻¹ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ v) ≤ v ⬝ᵥ v := by
  let u := A⁻¹ *ᵥ v
  let w := A⁻¹ᵀ *ᵥ u
  have e : v ⬝ᵥ w = u ⬝ᵥ u := dotProduct_transpose_mulVec A⁻¹ v u
  have b : w ⬝ᵥ w ≤ u ⬝ᵥ u := by
    change w ⬝ᵥ (A⁻¹ᵀ *ᵥ u) ≤ _
    rw [dotProduct_transpose_mulVec]
    unfold w
    rw [mulVec_mulVec,normalizer_inverse_square hn]
    exact intersection_quadratic_le p u
  have nn : 0 ≤ (v-w) ⬝ᵥ (v-w) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w v,e] at nn
  change u ⬝ᵥ u ≤ _
  linarith only [nn,b]

theorem exactTest_sub_frame {a b : RealCovector} (ha : SmoothCovector a)
    (hb : SmoothCovector b) {y : Resolved} (F : SurfaceFrame y) :
    exactTest (a-b) F.index F.parameter.val =
      exactTest a F.index F.parameter.val - exactTest b F.index F.parameter.val := by
  have da := (ha F).differentiableAt (by simp)
  have db := (hb F).differentiableAt (by simp)
  unfold exactTest
  rw [covChart_sub]
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,ContinuousAlternatingMap.sub_apply,dOne_apply (da.sub db),dOne_apply da,dOne_apply db,
    fderiv_sub da db]
  simp
  ring

theorem quadraticRows_difference (M : IndependentMarking) (a b : SmoothPotentialTriple)
    (y : Resolved) (i j : Fin 3) :
    M.quadraticRows b.val y i j - M.quadraticRows a.val y i j =
      M.testMoment (b.val i - a.val i) (exactTest (b.val j)) y +
      M.testMoment (a.val i) (exactTest (b.val j - a.val j)) y := by
  let F := M.atlas.frame y
  let E := fun (a : RealCovector) => exactTest a F.index F.parameter.val
  let c := 2 * Complex.normSq F.index.areaCoefficient
  change formPfCross (E (b.val i)) (E (b.val j)) / c -
      formPfCross (E (a.val i)) (E (a.val j)) / c =
    formPfCross (E (b.val i - a.val i)) (E (b.val j)) / c +
      formPfCross (E (a.val i)) (E (b.val j - a.val j)) / c
  unfold E
  rw [exactTest_sub_frame (b.property i) (a.property i),
    exactTest_sub_frame (b.property j) (a.property j),←sub_div,←add_div,pf_cross_variation]

end Ricci5.Kummer.Forms.IndependentMarking
