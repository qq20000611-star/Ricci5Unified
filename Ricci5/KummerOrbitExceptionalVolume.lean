import Ricci5.KummerOrbitExceptionalGramJets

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


open private pf_transform from Ricci5.KummerGlobalMongeDensity
open LinearMap.BilinForm
open scoped ENNReal

theorem alternating_det (U : Two) :
    (LinearMap.BilinForm.toMatrix tangentBasis (twoEvaluation U)).det = formPf U ^ 2 := by
  let w := fun i j => twoEvaluation U (oriented i) (oriented j)
  let W : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0,w 0 1,w 0 2,w 0 3; -w 0 1,0,w 1 2,w 1 3;
       -w 0 2,-w 1 2,0,w 2 3; -w 0 3,-w 1 3,-w 2 3,0]
  have a : LinearMap.BilinForm.toMatrix tangentBasis (twoEvaluation U) = W := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,tangentBasis_val,tangentBasis_val]
    change w i j = _
    fin_cases i <;> fin_cases j <;> first | rfl | exact twoEvaluation_self _ _ | exact twoEvaluation_skew _ _ _
  rw [a,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  change _ = (w 0 1 * w 2 3 - w 0 2 * w 1 3 + w 0 3 * w 1 2)^2
  simp [W,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove]
  ring

theorem UnitWedge.metric_det {B : ChartTriple} (h : UnitWedge B) :
    (LinearMap.BilinForm.toMatrix tangentBasis (tripleMetric B)).det = formPf (B 0) ^ 2 := by
  have s : wedgeSign B ≠ 0 := by unfold wedgeSign; split <;> norm_num
  have p (x y) : B 0 ![x,y] = B 0 ![h.quat 0 x,h.quat 0 y] := by
    apply mul_left_cancel₀ s
    rw [←h.fundamental,←h.fundamental,h.isometry]
  have e := pf_transform (T:=LinearMap.toContinuousLinearMap (h.quat 0)) p
  have d : (h.quat 0).det = 1 := mul_right_cancel₀ h.pos.ne' (e.symm.trans (one_mul _).symm)
  let g : LinearMap.BilinForm ℝ C2 := tripleMetric B
  have a : g.compLeft (h.quat 0) = wedgeSign B • twoEvaluation (B 0) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact h.fundamental 0 x y
  have m := congrArg (fun f : LinearMap.BilinForm ℝ C2 =>
    (LinearMap.BilinForm.toMatrix tangentBasis f).det) a
  rw [LinearMap.BilinForm.toMatrix_compLeft,Matrix.det_mul,Matrix.det_transpose,
    LinearMap.det_toMatrix,d,one_mul,map_smul,Matrix.det_smul,alternating_det,Fintype.card_fin] at m
  have w : wedgeSign B ^ 4 = 1 := by unfold wedgeSign;split <;> norm_num
  rw [w,one_mul] at m
  exact m

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple} {a K q D H : ℝ}

def surfaceDensity (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    {y : Resolved} (F : SurfaceFrame y) :=
  Real.sqrt (Matrix.det (Matrix.of (fun i j : Fin 4 =>
    M.limitMetric A u y ((realFrame F).symm (tangentBasis i)) ((realFrame F).symm (tangentBasis j)))))

theorem PointwiseSolution.surfaceDensity_eq (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) :
    M.surfaceDensity A u F = Complex.normSq F.index.areaCoefficient := by
  unfold surfaceDensity
  simp only [sol.surface_metric F hf,ContinuousLinearEquiv.apply_symm_apply]
  have eq : Matrix.of (fun i j : Fin 4 => tripleMetric (M.limitTriple A u F) (tangentBasis i) (tangentBasis j)) =
      LinearMap.BilinForm.toMatrix tangentBasis (tripleMetric (M.limitTriple A u F)) := by
    ext i j; rw [LinearMap.BilinForm.toMatrix_apply]; rfl
  rw [eq]
  have t := (div_eq_iff (area_nonzero F.index)).mp (sol.gram F hf 0 0)
  rw [cross_diagonal,Matrix.one_apply_eq,one_mul] at t
  rw [(sol.unit F hf).metric_det,Real.sqrt_sq (sol.unit F hf).pos.le]
  linarith

def kummerVolume : Measure Resolved := (2:ℝ≥0∞)⁻¹ • flatMeasure

def HasMetricVolume (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (μ : Measure Resolved) : Prop :=
  ∀ {y : Resolved} (F : SurfaceFrame y), y ∈ F.index.active M.atlas.S →
    μ.restrict F.chart.source = ENNReal.ofReal (M.surfaceDensity A u F) •
      (windowHaar.restrict F.chart.target).map F.chart.symm

theorem PointwiseSolution.metricVolume (sol : M.PointwiseSolution A a K q D H u) :
    M.HasMetricVolume A u kummerVolume := by
  intro y F hf
  let i := F.index
  let : Nonempty i.domain := ⟨F.parameter⟩
  rw [sol.surfaceDensity_eq F hf]
  change ((2:ℝ≥0∞)⁻¹ • flatMeasure).restrict i.chart.source = ENNReal.ofReal
    (Complex.normSq i.areaCoefficient) • (windowHaar.restrict i.chart.target).map i.chart.symm
  rw [Measure.restrict_smul,flat_chart_restrict,smul_smul,←mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]

theorem kummerVolume_integral (f : Resolved → ℝ) :
    (∫ y, f y ∂kummerVolume) = (∫ y, f y ∂flatMeasure) / 2 := by
  rw [kummerVolume,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  ring

theorem metric_trace_eq (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (Q : Tip → GlobalModeForm) (i l : ModeIndex) :
    (∫ y, M.modeTrace A u (Q i.1) (Q l.1) i.2 l.2 y ∂kummerVolume) =
      M.halfTraceGram A u Q i l := kummerVolume_integral _

end Ricci5.Kummer.Forms.IndependentMarking
