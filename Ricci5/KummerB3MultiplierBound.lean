import Ricci5.KummerB3Density
import Ricci5.KummerB3CompactSlope

/-! # From entrywise multiplication to norm estimates on two-forms -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator


def magnitude (A : Mat) := Real.sqrt (tensorPair A A)

theorem magnitude_sq (A : Mat) : magnitude A ^ 2 = tensorPair A A :=
  Real.sq_sqrt (pair_self_nonneg A)

theorem magnitude_nn (A : Mat) : 0 ≤ magnitude A := Real.sqrt_nonneg _

theorem magnitude_le (A : Mat) (i j) : |A i j| ≤ magnitude A :=
  (Real.le_sqrt (abs_nonneg _) (pair_self_nonneg A)).mpr (by rw [sq_abs]; exact entry_le A i j)

theorem contraction_estimate {A B : Mat} {ε : ℝ} (h : ∀ i j, |A i j| ≤ ε*magnitude B) :
    pair A A ≤ (4*ε)^2 * pair B B := by
  have e : tensorPair A A ≤ ∑ _ : I, ∑ _ : I, (ε*magnitude B)^2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_pow,magnitude_sq] at e
  norm_num [pair] at e ⊢
  linarith

namespace FormSpace
variable (F : FormSpace μ H) {ε : ℝ} {D : End H}

theorem multiplier (he : 0 < ε)
    (h : ∀ v, ∀ᵐ x ∂μ, ∀ i j, |F.val (D v) x i j| ≤ ε*magnitude (F.val v x)) :
    ‖D‖ ≤ 4*ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,F.eval,F.eval,
    ← integral_const_mul]
  exact integral_mono_ae (F.integrable _ _) ((F.integrable _ _).const_mul _)
    ((h v).mono fun _ e => contraction_estimate e)

theorem slope_entry {G : ℝ → End H} {W : ℝ → X → Mat → Mat} {t s : ℝ}
    (a : ∀ v, F.val (G t v) =ᵐ[μ] fun x => W t x (F.val v x))
    (b : ∀ v, F.val (G s v) =ᵐ[μ] fun x => W s x (F.val v x)) (v) :
    ∀ᵐ x ∂μ, ∀ i j, F.val (slope G t s v) x i j =
      slope (fun r => W r x (F.val v x) i j) t s := by
  simp only [slope_def_module,_root_.smul_apply,_root_.sub_apply]
  filter_upwards [a v,b v,F.sub (G s v) (G t v),F.smul ((s-t)⁻¹) (G s v - G t v)] with x e f g u
  intro i j
  rw [u,g,e,f]
  rfl

end FormSpace

end Ricci5.Kummer.Projection.Tensor

