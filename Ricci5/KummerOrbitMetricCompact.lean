import Ricci5.KummerOrbitMetricSmooth
import Ricci5.KummerCompactLipschitz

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


def metricEntries (B : ChartTriple) : Fin 4 → Fin 4 → ℝ :=
  fun i j => canonicalMetric B (oriented i) (oriented j)

theorem DefiniteFrame.entries_smooth {B : ChartTriple} (h : DefiniteFrame B) :
    ContDiffAt ℝ ∞ metricEntries B :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ => h.metric_smooth _ _

def unitRegion (G : ℝ) : Set ChartTriple :=
  closedBall 0 G ∩ {B | 1/4 ≤ formPf (B 0)} ∩
    {B | ∀ i, formPf (B i) = formPf (B 0)} ∩
    {B | ∀ i j, i ≠ j → formPfCross (B i) (B j) = 0}

theorem unitRegion_compact (G : ℝ) : IsCompact (unitRegion G) := by
  let _ := two_finite
  have c (i : Fin 3) : Continuous (fun B : ChartTriple => formPf (B i)) :=
    pf_continuous.comp (continuous_apply i)
  apply IsCompact.inter_right
  · apply IsCompact.inter_right
    · exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (c 0))
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (c i) (c 0)
  simp only [ofPred_forall]
  have t (i j : Fin 3) : Continuous (fun X : ChartTriple => (X i,X j)) := by fun_prop
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (cross_continuous.comp (t i j)) continuous_const

theorem unitRegion_unit {G : ℝ} {B : ChartTriple} (h : B ∈ unitRegion G) : UnitWedge B :=
  ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) h.1.1.2,h.1.2,h.2⟩

theorem metric_comparison (G : ℝ) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ B ∈ unitRegion G, ∀ C : ChartTriple, ‖B-C‖ < δ →
      DefiniteFrame C ∧
      ‖(fun i j => tripleMetric B (oriented i) (oriented j)) - metricEntries C‖ ≤ L * ‖B-C‖ := by
  have hk := unitRegion_compact G
  have sub : unitRegion G ⊆ {B | DefiniteFrame B} := fun _ h => (unitRegion_unit h).definite
  obtain ⟨d,dp,near⟩ := hk.exists_cthickening_subset_open definite_open sub
  obtain ⟨ε,L,ep,lp,est⟩ := compact_lip_near hk (f:=metricEntries)
    (fun _ h => (unitRegion_unit h).definite.entries_smooth.of_le (by simp))
  refine ⟨min d ε,L,lt_min dp ep,lp,?_⟩
  intro B h C hc
  obtain ⟨a,b⟩ := lt_min_iff.mp hc
  have e : (fun i j => tripleMetric B (oriented i) (oriented j)) = metricEntries B := by
    unfold metricEntries
    rw [(unitRegion_unit h).canonical_eq]
  rw [e]
  exact ⟨near (mem_cthickening_of_dist_le C B d _ h (by rw [dist_comm,dist_eq_norm];exact a.le)),
    est B h C b⟩

theorem gram_region {B : ChartTriple} {G : ℝ} (i : ChartIndex)
    (g : ∀ j k, formPfCross (B j) (B k) / (2 * Complex.normSq i.areaCoefficient) =
      (1:Mat) j k) (bd : ‖B‖ ≤ G) : B ∈ unitRegion G := by
  have h := unitWedge_of_gram i g
  refine ⟨⟨⟨mem_closedBall_zero_iff.mpr bd,?_⟩,h.equal⟩,h.orth⟩
  have e := (div_eq_iff (area_nonzero i)).mp (g 0 0)
  rw [cross_diagonal,Matrix.one_apply_eq,one_mul] at e
  have lo : 1/4 ≤ Complex.normSq i.areaCoefficient := by
    cases i with
    | window => norm_num [ChartIndex.areaCoefficient]
    | cap b s => cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_div]
  change (1:ℝ)/4 ≤ formPf (B 0)
  linarith

end Ricci5.Kummer.Forms.IndependentMarking
