import Ricci5.KummerOrbitVariationLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool} {u v : OrbitSeq}
  {A : Mat} {a K q D H : ℝ}

def mixedVariation (M : IndependentMarking) (u v : OrbitSeq) (y : Resolved) (i : Fin 3) : Period :=
  fun j => framePair (M.atlas.frame y) (M.atlasLimit v y i) (M.atlasLimit u y j)

def variationRows (M : IndependentMarking) (A : Mat) (u v : OrbitSeq)
    (y : Resolved) (i : Fin 3) : Period :=
  fun j => (A *ᵥ M.projectedRows v y i) j +
    (M.mixedVariation u v y i j + M.mixedVariation u v y j i)/2

def variationSquare (M : IndependentMarking) (A : Mat) (u v : OrbitSeq) (y : Resolved) :=
  ∑ i, rowSquare (M.variationRows A u v y i)

theorem PointwiseSolution.mixed_estimate (sol : M.PointwiseSolution A a K q D H u)
    (r : M.Realizes p s) (h : RowBounded M v) (y : Resolved) :
    (∑ i, rowSquare (M.mixedVariation u v y i)) ≤
      M.variationDensity v y * M.frameDensity y (M.atlasLimit u y) := by
  let F := M.atlas.frame y
  have l := (h.frames F).limit
  have cv (i j) : Tendsto (fun n => M.correctionRows u ((v n).val i) y j)
      atTop (𝓝 (M.mixedVariation u v y i j)) :=
    framePair_limit F (tendsto_pi_nhds.mp l i) tendsto_const_nhds
  have left : Tendsto (fun n => ∑ i, rowSquare (M.correctionRows u ((v n).val i) y))
      atTop (𝓝 (∑ i, rowSquare (M.mixedVariation u v y i))) := by
    unfold rowSquare dotProduct
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (cv i j).mul (cv i j)
  apply le_of_tendsto_of_tendsto left ((((M.frameDensity_cont y).tendsto _).comp l).mul_const _)
  filter_upwards with n
  change _ ≤ M.tripleEnergy (v n).val y * _
  rw [tripleEnergy,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => sol.correction_square r _ _

theorem projection_le (hn : A * intersection p * Aᵀ = 1)
    (u : OrbitSeq) (y : Resolved) :
    M.projectedSquare v y ≤ 2 * M.variationSquare A u v y +
      2 * ∑ i, rowSquare (M.mixedVariation u v y i) := by
  let X := M.mixedVariation u v y
  let R := M.variationRows A u v y
  let P := M.projectedRows v y
  have l : A⁻¹ * A = 1 := by
    have e : A * (intersection p * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans hn
    rw [Matrix.inv_eq_right_inv e]
    exact mul_eq_one_comm.mp e
  have row (i) : rowSquare (P i) ≤ 2 * rowSquare (R i) + rowSquare (X i) +
      ∑ j, X j i * X j i := by
    have b := normalizer_inverse_nonexpansive hn (A *ᵥ P i)
    rw [mulVec_mulVec,l,one_mulVec] at b
    apply b.trans
    unfold rowSquare dotProduct
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have eq : R i j = (A *ᵥ P i) j + (X i j + X j i)/2 := rfl
    rw [eq]
    nlinarith only [sq_nonneg ((A *ᵥ P i) j + X i j + X j i),sq_nonneg (X i j - X j i)]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => row i).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_comm (f:=fun i j => X j i * X j i)]
  change 2 * M.variationSquare A u v y + (∑ i, rowSquare (X i)) +
    (∑ i, rowSquare (X i)) ≤ 2 * M.variationSquare A u v y + 2 * (∑ i, rowSquare (X i))
  linarith


theorem RowBounded.nonneg (h : RowBounded M v) (r : M.Realizes p s) (y : Resolved) :
    0 ≤ M.variationDensity v y := by
  apply ge_of_tendsto (((M.frameDensity_cont y).tendsto _).comp
    (h.frames (M.atlas.frame y)).limit)
  exact Eventually.of_forall fun _ => M.tripleEnergy_nonneg r _ _

theorem PointwiseSolution.variation_coercive (sol : M.PointwiseSolution A a K q D H u)
    (r : M.Realizes p s) (d : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (ha : 0 < a) (small : |K * gain a| ≤ 1/8) (h : RowBounded M v)
    {g : Resolved → ℝ} (gi : Integrable g flatMeasure)
    (bd : ∀ y, M.variationSquare A u v y ≤ g y) :
    (∫ y, M.variationDensity v y ∂flatMeasure) ≤
      (64/7:ℝ) * ∫ y, g y ∂flatMeasure := by
  obtain ⟨pi,ei,le⟩ := h.integral r d
  have cmp (y) : M.projectedSquare v y ≤ 2 * g y + (1/32:ℝ) * M.variationDensity v y := by
    apply (projection_le (M:=M) (v:=v) hn u y).trans
    have t := (sol.mixed_estimate r h y).trans (mul_le_mul_of_nonneg_left
      (sol.density_small ha small y) (h.nonneg r y))
    linarith only [t,bd y]
  have z := integral_mono pi ((gi.const_mul 2).add (ei.const_mul (1/32:ℝ))) cmp
  simp only [Pi.add_apply] at z
  rw [integral_add (gi.const_mul 2) (ei.const_mul (1/32:ℝ)),
    integral_const_mul,integral_const_mul] at z
  linarith only [z,le]

theorem projected_axis (M : IndependentMarking) (v : OrbitSeq) (A : Mat) (y : Resolved) (i j : Fin 3) :
    (A *ᵥ M.projectedRows v y i) j =
      framePair (M.atlas.frame y) (M.atlasLimit v y i)
        (M.axisField A (M.atlas.frame y).index (M.atlas.frame y).parameter.val j) := by
  let F := M.atlas.frame y
  exact M.axisSymbol_eval A F.index F.parameter.val (M.atlasLimit v y i) j

end Ricci5.Kummer.Forms.IndependentMarking
