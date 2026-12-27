import Ricci5.KummerOrbitCriticalLimit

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

set_option synthInstance.maxHeartbeats 500000
local instance instCriticalVariationTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool}
  {R k D : ℝ} {v : OrbitSeq}

variable {A : Mat} {K q E H : ℝ} {u : OrbitSeq}

theorem critical_absorb_point {c t w l z f e g : ℝ}
    (cp : 0 < c) (tp : 0 ≤ t) (wp : 0 ≤ w) (ep : 0 ≤ e)
    (p : z ≤ 2*g + 2*f) (h : f ≤ e*l)
    (sm : c*l ≤ 1/4) (sl : l ≤ 1/64) :
    (c*w+t)*z ≤ 2*((c*w+t)*g) + (1/2)*(w*e) + (t/32)*e := by
  have a := mul_le_mul_of_nonneg_left sm (mul_nonneg wp ep)
  have b := mul_le_mul_of_nonneg_left sl (mul_nonneg tp ep)
  have d := mul_le_mul_of_nonneg_left (p.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))) (add_nonneg (mul_nonneg cp.le wp) tp)
  linarith only [a,b,d]

theorem PointwiseSolution.critical_coercive (sol : M.PointwiseSolution A (R^8) K q E H u)
    (r : M.Realizes p s) (det : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D) (reg : M.ShiftRegion k (D*R^8) R)
    (sm : |K*gain (R^8)| ≤ 1/8) (tiny : criticalRate D * (K*gain (R^8))^2 ≤ 1/4)
    (h : RowBounded M v) {g : Resolved → ℝ} (gi : Integrable g flatMeasure)
    (gp : ∀ y, 0 ≤ g y) (bd : ∀ y, M.variationSquare A u v y ≤ g y) :
    (∫ y, criticalWeight (R^8) y * M.variationDensity v y ∂flatMeasure) ≤
      5 * ∫ y, rowWeight D k R y * g y ∂flatMeasure := by
  obtain ⟨wi,pi,le⟩ := h.critical r det hr hk hd reg
  have ei := (h.integral r det).2.1
  let W := rowWeight D k R
  let w := criticalWeight (R^8)
  let t := exteriorRate D k R
  have ap := pow_pos hr 8
  have cp := criticalRate_pos hd
  have tp := exteriorRate_nonneg hr hk hd
  have wc := rowWeight_cont D k hr
  obtain ⟨C,bc⟩ := isCompact_univ.exists_bound_of_continuousOn wc.continuousOn
  have wg : Integrable (fun y => W y * g y) flatMeasure :=
    gi.bdd_mul wc.aestronglyMeasurable (ae_of_all _ fun y => bc y (mem_univ y))
  have cmp (y) : W y * M.projectedSquare v y ≤
      2 * (W y * g y) + (1/2)*(w y * M.variationDensity v y) +
        (t/32)*M.variationDensity v y := by
    apply critical_absorb_point cp tp (criticalWeight_pos ap y).le (h.nonneg r y)
      ((projection_le (M:=M) (v:=v) hn u y).trans (add_le_add
        (mul_le_mul_of_nonneg_left (bd y) (by norm_num)) le_rfl))
      (sol.mixed_estimate r h y) _ (sol.density_small ap sm y)
    exact (mul_le_mul_of_nonneg_left (sol.frame_gain hr y) cp.le).trans tiny
  have z := le.trans (integral_mono pi (((wg.const_mul 2).add (wi.const_mul (1/2))).add
    (ei.const_mul (t/32))) cmp)
  rw [integral_add' ((wg.const_mul 2).add (wi.const_mul (1/2))) (ei.const_mul (t/32)),
    integral_add' (wg.const_mul 2) (wi.const_mul (1/2)),integral_const_mul,
    integral_const_mul,integral_const_mul] at z
  have g0 : t * (∫ y, g y ∂flatMeasure) ≤ ∫ y, W y * g y ∂flatMeasure := by
    rw [←integral_const_mul]
    exact integral_mono (gi.const_mul t) wg (fun y =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (mul_nonneg cp.le (criticalWeight_pos ap y).le)) (gp y))
  have base := sol.variation_coercive r det hn ap sm h gi bd
  have v0 := mul_le_mul_of_nonneg_left base tp
  have pos : 0 ≤ ∫ y, W y * g y ∂flatMeasure := integral_nonneg (μ:=flatMeasure) (fun y => mul_nonneg (rowWeight_nonneg hr hk hd y) (gp y))
  unfold W t at *
  linarith only [z,v0,g0,pos]


theorem PointwiseSolution.critical_chart (sol : M.PointwiseSolution A (R^8) K q E H u)
    (r : M.Realizes p s) (det : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D) (reg : M.ShiftRegion k (D*R^8) R)
    (sm : |K*gain (R^8)| ≤ 1/8) (tiny : criticalRate D * (K*gain (R^8))^2 ≤ 1/4)
    (h : RowBounded M v) {b : Resolved → ModeSite}
    (cover : ∀ y, y ∈ (b y).region ∧ (b y).active M)
    {g : Resolved → ℝ} (gi : Integrable g flatMeasure)
    (bd : ∀ y i, ‖(b y).linearRow M A u v ((b y).coord y) i‖^2 ≤ g y) :
    (∫ y, criticalWeight (R^8) y * M.variationDensity v y ∂flatMeasure) ≤
      180 * ∫ y, rowWeight D k R y * g y ∂flatMeasure := by
  have gp (y) := (sq_nonneg _).trans (bd y 0)
  have t := sol.critical_coercive r det hn hr hk hd reg sm tiny h (gi.const_mul 36)
    (fun y => mul_nonneg (by norm_num) (gp y)) (fun y => by
      have e := (b y).variation_bound (cover y).2 (fun F => sol.convergence F)
        h.frames (cover y).1.2 (bd y)
      rwa [(b y).point_coord (cover y).1] at e)
  simp only [mul_left_comm (rowWeight D k R _) (36:ℝ),integral_const_mul] at t
  linarith only [t]

end Ricci5.Kummer.Forms.IndependentMarking
