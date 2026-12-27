import Ricci5.KummerConePolar
import Ricci5.KummerRelativeConeRead
import Ricci5.KummerRelativeDensity
import Ricci5.KummerParametricMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A compact family of actual normalized cone matrices. The small
quantity is the product of the two shell parameters. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric Annular

abbrev ShellLabel := (ℝ × ℝ) × E

def shellLabels (ε : ℝ) : Set ShellLabel :=
  (((Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 64) ∩ {q : ℝ × ℝ | q.1*q.2 ≤ ε}) ×ˢ unitCenters)

def shellMetric (v : ℝ × ShellLabel) : MetricField :=
  relativePolar v.2.1.1 v.2.1.2 v.1

theorem shellLabels_compact (ε : ℝ) : IsCompact (shellLabels ε) :=
  ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.mul continuous_snd) continuous_const)).prod unitCenters_compact

theorem coneLabel_mem {P : BackgroundScale} {r ε : ℝ} {z : C2}
    (small : SmallScale P ε) (le : P.a ≤ r) (unit : flatNorm z = 1) :
    coneLabel P r z ∈ shellLabels ε := by
  have hr := P.ha.trans_le le
  have h : P.a/r ≤ 1 := (div_le_one hr).mpr le
  have t : 0 ≤ P.a/r := div_nonneg P.ha.le hr.le
  have u := div_nonneg (sq_nonneg r) P.hS.le
  refine ⟨⟨⟨⟨pow_nonneg t 4,pow_le_one₀ t h⟩,le_min u (by norm_num),min_le_right _ _⟩,?_⟩,?_⟩
  · change (P.a/r)^4 * min (r^2/P.S) 64 ≤ ε
    calc
      _ ≤ (P.a/r)^4 * (r^2/P.S) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg t 4)
      _ = (P.a/r)^2 * (P.a^2/P.S) := by field_simp
      _ ≤ P.a^2/P.S := mul_le_of_le_one_left
        (div_nonneg (sq_nonneg _) P.hS.le) (pow_le_one₀ t h)
      _ ≤ ε := small.2.2.le
  · change flatNorm (coord.symm (coord z)) = 1
    rwa [ContinuousLinearEquiv.symm_apply_apply]

theorem shell_metric_box :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {δ : ℝ}, δ ≤ 1/4 →
    SmoothMetricBox (shellLabels ε) Prod.snd 1 (1/2) δ shellMetric := by
  obtain ⟨ε,he,dens⟩ := relative_density
  refine ⟨ε,he,?_⟩
  intro δ le
  refine ⟨shellLabels_compact ε,continuous_snd,by norm_num,?_,?_⟩
  · rintro ⟨⟨b,a⟩,x⟩ ⟨_,h,hx⟩ i j
    change a ∈ shellLabels ε at h
    have lo := unitCenters_lower h.2 (closedBall_subset_closedBall le hx)
    have hw : 0 < flatNorm (coord.symm x) := lt_of_lt_of_le (by norm_num) lo
    have cs : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : (ℝ × ShellLabel) × E =>
        (u.1.1,u.1.2.1,u.2)) ((b,a),x) := by fun_prop
    exact (relativePolar_smooth (z:=(b,a.1,x)) h.1.1.1.1 hw i j).comp ((b,a),x) cs
  · rintro ⟨⟨b,a⟩,x⟩ ⟨hb,h,hx⟩
    change a ∈ shellLabels ε at h
    have lo := unitCenters_lower h.2 (closedBall_subset_closedBall le hx)
    have hw : 0 < flatNorm (coord.symm x) := lt_of_lt_of_le (by norm_num) lo
    exact cone_polar_positive (momentum_posN (mul_nonneg h.1.1.1.1 (by positivity : 0 ≤ b^4)) hw a.1.2)
      (dens h.1.1.1.1 h.1.1.2.1 h.1.2 hb lo) hw

end Ricci5.Kummer.RealGeometry
