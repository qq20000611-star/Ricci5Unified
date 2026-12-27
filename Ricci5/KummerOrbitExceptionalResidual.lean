import Ricci5.KummerOrbitExceptionalEnergy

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}
variable {p : Labels} {s : Tip → Bool}

def seedResidual (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (b : Tip) (w : RealCovector) (y : Resolved) :=
  rowSquare (M.pairedDerivative w y - M.representativeData A u b (M.seedMoment A u b) w y)

theorem PointwiseSolution.residual_integrable (sol : M.PointwiseSolution A a K q D H u)
    (b : Tip) {w : RealCovector} (hw : SmoothCovector w) :
    Integrable (M.seedResidual A u b w) flatMeasure := by
  have c := (contMDiff_pi_space.mpr (M.paired_smooth hw)).continuous.sub
    (sol.data_continuous b (M.seedMoment A u b) hw)
  have t : Continuous (M.seedResidual A u b w) :=
    continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).comp c).mul ((continuous_apply j).comp c)
  exact t.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem PointwiseSolution.density_small (sol : M.PointwiseSolution A a K q D H u)
    (ha : 0 < a) (small : |K * gain a| ≤ 1/8) (y : Resolved) :
    M.frameDensity y (M.atlasLimit u y) ≤ 1/64 := by
  have e : errorSize a = gain a * a^(5/4:ℝ) := by
    rw [errorSize,gain,← Real.rpow_add ha]; norm_num
  have w : a^(5/4:ℝ) ≤ physicalWeight a y :=
    Real.rpow_le_rpow ha.le (radius_lower ha y) (by norm_num)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (physicalWeight_pos ha y))
  apply (sol.weight y).2.trans
  rw [e,←mul_assoc,mul_pow,←sq_abs (K*gain a),mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) w 2)
    ((pow_le_pow_left₀ (abs_nonneg _) small 2).trans (by norm_num)) (sq_nonneg _) (sq_nonneg _)

theorem PointwiseSolution.residual_step (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1) (det : M.densityClose)
    (ha : 0 < a) (small : |K * gain a| ≤ 1/8)
    (b : Tip) {w z : RealCovector} (hw : SmoothCovector w) (hz : SmoothCovector z)
    {ε : ℝ} (err : ∀ y j, |M.pairedDerivative z y j -
      M.representativeData A u b (M.seedMoment A u b) w y j| ≤ ε) :
    (∫ y, M.seedResidual A u b z y ∂flatMeasure) ≤
      7 * ε^2 + (∫ y, M.seedResidual A u b w y ∂flatMeasure)/4 := by
  let f := M.representativeData A u b (M.seedMoment A u b)
  let r := M.seedResidual A u b
  let d := z-w
  have hd : SmoothCovector (z-w) := smoothCovector_sub hz hw
  have ie := (M.exactEnergy_integral h hd).1
  have ir := (M.rowEnergy_cont hd).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have er (y) : rowSquare (M.pairedDerivative z y - f w y) ≤ 3*ε^2 := rowSquare_le (err y)
  have row : (∫ y, M.rowEnergy d y ∂flatMeasure) ≤
      6*ε^2 + 2*(∫ y, r w y ∂flatMeasure) := by
    have iw := sol.residual_integrable b hw
    have aux (y) : M.rowEnergy d y ≤ 6*ε^2 + 2*r w y := by
      have e := rowSquare_add (M.pairedDerivative z y - f w y) (f w y - M.pairedDerivative w y)
      rw [sub_add_sub_cancel] at e
      have rev : rowSquare (f w y - M.pairedDerivative w y) = r w y := by
        rw [←neg_sub, rowSquare,neg_dotProduct,dotProduct_neg,neg_neg]; rfl
      rw [rev] at e
      change rowSquare (M.pairedDerivative (z-w) y) ≤ _
      rw [M.pairedDerivative_sub hz hw,Pi.sub_apply]
      linarith only [e,er y]
    have m := integral_mono ir ((integrable_const (6*ε^2)).add (iw.const_mul 2)) aux
    simp only [Pi.add_apply] at m
    rw [integral_add (integrable_const _) (iw.const_mul 2),integral_const_mul 2] at m
    simpa [r,d] using m
  have aux (y) : r z y ≤ 6*ε^2 + (1/32)*M.exactEnergy d y := by
    have e := rowSquare_add (M.pairedDerivative z y - f w y) (f w y - f z y)
    rw [sub_add_sub_cancel] at e
    have bd : rowSquare (f w y - f z y) ≤ M.exactEnergy d y * (1/64) :=
      (sol.data_difference h hn b _ hw hz y).trans
        (mul_le_mul_of_nonneg_left (sol.density_small ha small y) (M.exactEnergy_nonneg h _ _))
    change rowSquare (M.pairedDerivative z y - f z y) ≤ _
    linarith only [e,bd,er y]
  have m := integral_mono (sol.residual_integrable b hz)
    ((integrable_const (6*ε^2)).add (ie.const_mul (1/32))) aux
  simp only [Pi.add_apply] at m
  rw [integral_add (integrable_const _) (ie.const_mul _),integral_const_mul (1/32)] at m
  simp only [integral_const,probReal_univ,one_smul] at m
  unfold d r at row
  linarith only [row,m,M.exactEnergy_le_rows h det hd,sq_nonneg ε]

end Ricci5.Kummer.Forms.IndependentMarking
