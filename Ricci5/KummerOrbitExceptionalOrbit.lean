import Ricci5.KummerOrbitExceptionalResidual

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

theorem PointwiseSolution.residual_coercive (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1) (det : M.densityClose)
    (ha : 0 < a) (small : |K * gain a| ≤ 1/8)
    (b : Tip) {w z : RealCovector} (hw : SmoothCovector w) (hz : SmoothCovector z) :
    (∫ y, M.exactEnergy (z-w) y ∂flatMeasure) ≤
      20*((∫ y, M.seedResidual A u b z y ∂flatMeasure) +
        (∫ y, M.seedResidual A u b w y ∂flatMeasure)) := by
  let f := M.representativeData A u b (M.seedMoment A u b)
  let r := M.seedResidual A u b
  have hd : SmoothCovector (z-w) := smoothCovector_sub hz hw
  have ie := (M.exactEnergy_integral h hd).1
  have ir := (M.rowEnergy_cont hd).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have aux (y) : M.rowEnergy (z-w) y ≤
      4*(r z y + r w y) + (1/32)*M.exactEnergy (z-w) y := by
    let P := M.pairedDerivative
    have bd : rowSquare (f w y - f z y) ≤ M.exactEnergy (z-w) y * (1/64) :=
      (sol.data_difference h hn b _ hw hz y).trans
        (mul_le_mul_of_nonneg_left (sol.density_small ha small y) (M.exactEnergy_nonneg h _ _))
    have neg (v : Period) : rowSquare (-v) = rowSquare v := by
      rw [rowSquare,neg_dotProduct,dotProduct_neg,neg_neg];rfl
    have e := rowSquare_add ((P z y - f z y) + -(P w y - f w y)) (-(f w y - f z y))
    have l := rowSquare_add (P z y - f z y) (-(P w y - f w y))
    rw [show (P z y - f z y) + -(P w y - f w y) + -(f w y - f z y) =
      P z y - P w y by abel,neg] at e
    rw [neg] at l
    change rowSquare (M.pairedDerivative (z-w) y) ≤
      4*(rowSquare (P z y - f z y) + rowSquare (P w y - f w y)) + _
    rw [M.pairedDerivative_sub hz hw,Pi.sub_apply]
    change rowSquare (P z y - P w y) ≤ _
    linarith only [e,l,bd]
  have iz := sol.residual_integrable b hz
  have iw := sol.residual_integrable b hw
  have m := integral_mono ir (((iz.add iw).const_mul 4).add (ie.const_mul (1/32))) aux
  rw [integral_add' ((iz.add iw).const_mul 4) (ie.const_mul (1/32)),
    integral_const_mul,integral_const_mul,integral_add' iz iw] at m
  have nn : 0 ≤ ∫ y, M.exactEnergy (z-w) y ∂flatMeasure := integral_nonneg (M.exactEnergy_nonneg h _)
  linarith only [m,M.exactEnergy_le_rows h det hd,nn]

theorem PointwiseSolution.residual_sequence (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1) (det : M.densityClose)
    (ha : 0 < a) (small : |K * gain a| ≤ 1/8) (hp : ‖p‖ ≤ 1/8)
    (g : GaugeMetric) (gap : ∀ y, adjointGap (M.wedgeDensity y)) (b : Tip) :
    ∃ B : ℝ, 0 < B ∧ ∃ w : ℕ → RealCovector, ∀ n,
      SmoothCovector (w n) ∧ M.weightedCodifferential g (w n) = 0 ∧
      (∫ y, M.seedResidual A u b (w n) y ∂flatMeasure) ≤ (1/64)^n * B := by
  obtain ⟨z,hz,cz,_⟩ := sol.approx_step h hp g gap b (originTriple.property 0) one_pos
  let E (w) := ∫ y, M.seedResidual A u b w y ∂flatMeasure
  let B := |E z| + 1
  have pos : 0 < B := by unfold B;positivity
  have get (n : ℕ) : ∃ w, SmoothCovector w ∧ M.weightedCodifferential g w = 0 ∧
      E w ≤ (1/2)^n * B := by
    induction n with
    | zero =>
      refine ⟨z,hz,cz,?_⟩
      rw [pow_zero,one_mul]
      exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    | succ n ih =>
      obtain ⟨w,hw,cw,bw⟩ := ih
      have ep : 0 < (1/2:ℝ)^n * B / 28 := by positivity
      obtain ⟨v,hv,cv,ev⟩ := sol.approx_step h hp g gap b hw (Real.sqrt_pos.mpr ep)
      refine ⟨v,hv,cv,?_⟩
      apply (sol.residual_step h hn det ha small b hw hv ev).trans
      rw [Real.sq_sqrt ep.le,pow_succ]
      unfold E at bw
      linarith
  choose w e using get
  refine ⟨B,pos,fun n => w (6*n),fun n => ?_⟩
  simpa only [pow_mul,show (1/2:ℝ)^6 = 1/64 by norm_num] using e (6*n)

end Ricci5.Kummer.Forms.IndependentMarking
