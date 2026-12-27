import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitMetricSize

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


def MetricEstimate (M : IndependentMarking) (A : Mat) (a θ B D : ℝ)
    (u : ℕ → SmoothPotentialTriple) : Prop :=
  M.ScaleCover a θ fun y i o r t =>
    SpatialBound (M.tripleDifference A u i o r t) (B*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ)) ∧
    ∀ x ∈ ball (0:C2) (1/2),
      let U := M.approximateTriple A i o r t x
      let V := fun j => M.localTriple A u i o r t j x
      DefiniteFrame U ∧ UnitWedge V ∧
      ‖(fun k l => tripleMetric V (oriented k) (oriented l)) - metricEntries U‖ ≤
        D*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ)

theorem uniform_metric_estimate {B : ℝ} (bp : 0 ≤ B) (Z : ℝ) :
    ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ ∀ R ∈ Ioo (0:ℝ) δ,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {K q E H θ : ℝ} {u : ℕ → SmoothPotentialTriple},
    M.PointwiseSolution A (R^8) K q E H u →
    M.CapFrameBound (R^8) Z (1/64) → M.SpatialTriple A (R^8) θ B u →
    M.MetricEstimate A (R^8) θ B D u := by
  obtain ⟨F,fp,win⟩ := flat_frame_size
  let G := max Z F
  obtain ⟨ε,L,ep,lp,comp⟩ := metric_comparison (1+6*G)
  obtain ⟨δ,dp,small⟩ := gain_small B 1 (lt_min ep zero_lt_one)
  refine ⟨L*B,δ,mul_nonneg lp.le bp,dp,?_⟩
  intro R hr M p s h det A hn K q E H θ u sol cap spatial y
  obtain ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,reg⟩ := spatial y
  refine ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,reg,?_⟩
  intro x hx U V
  have hx' := closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)
  have g := sol.local_gram i o rp tp (dom hx')
  have ubd : ‖U‖ ≤ 6*G := by
    apply M.approximate_size h det hn
    cases i with
    | window w =>
      obtain ⟨_,_,tr⟩ := geom
      subst t
      exact (win M w o rp x).trans (le_max_right _ _)
    | cap b side =>
      obtain ⟨_,ho,hs,rr,tt⟩ := geom
      have a : o ∈ affineDomain := hs.trans (by core_bound)
      let z : affineDomain := ⟨o,a⟩
      have yz : chartParam b side z = y :=
        ((ChartIndex.cap b side).chart_symm_param z).symm.trans eq
      have k := cap b side z ho hs x hx' [] (by simp [Short]) (by simp)
      rw [yz] at k
      rw [rr,tt]
      exact k.trans (le_max_left _ _)
  have err : ‖V-U‖ ≤ B*(R^8)^(117/32:ℝ)/radiusAt (R^8) y^(5/4:ℝ) := by
    have a := (reg.2 0 (by decide) x hx).1
    rw [norm_iteratedFDeriv_zero] at a
    exact a
  have low := (err.trans (scale_error_le (pow_pos hr.1 8) bp y)).trans_lt (small R hr).1
  have vbd : ‖V‖ ≤ 1+6*G := by
    rw [←sub_add_cancel V U]
    exact (norm_add_le _ _).trans (add_le_add (lt_min_iff.mp low).2.le ubd)
  have k := comp V (gram_region i g vbd) U (lt_min_iff.mp low).1
  refine ⟨k.1,unitWedge_of_gram i g,k.2.trans ?_⟩
  rw [mul_assoc L B,div_eq_mul_inv, mul_assoc L]
  exact mul_le_mul_of_nonneg_left err lp.le

end Ricci5.Kummer.Forms.IndependentMarking
