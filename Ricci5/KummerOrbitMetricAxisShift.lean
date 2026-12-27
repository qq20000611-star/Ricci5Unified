import Ricci5.KummerOrbitMetricJetBound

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


open scoped Matrix.Norms.Operator

def matrixActionMap : Mat →L[ℝ] ChartTriple →L[ℝ] ChartTriple :=
  let _ := two_finite
  LinearMap.toContinuousLinearMap
    { toFun := matrixAct
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro X
        funext j
        exact map_add (tripleMap X) (A j) (B j)
      map_smul' := by
        intro c A
        apply ContinuousLinearMap.ext
        intro X
        funext j
        exact map_smul (tripleMap X) c (A j) }

theorem matrixAct_one : matrixAct 1 = ContinuousLinearMap.id ℝ ChartTriple := by
  apply ContinuousLinearMap.ext
  intro X
  funext j
  change tripleMap X ((1:Mat) j) = X j
  fin_cases j <;> simp [tripleMap,Matrix.one_apply]

theorem axis_shift_rate (C : ℝ) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧ ∀ a ∈ Ioo (0:ℝ) ε, ∀ p : Labels, ‖p‖ ≤ C →
      ‖matrixAct (normalizer a p) - ContinuousLinearMap.id ℝ ChartTriple‖ ≤ L*a^4 := by
  let Φ := matrixActionMap ∘ PeriodChart.frame
  have m : ContDiff ℝ 1 matrixActionMap := by
    exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Mat) (F:=ChartTriple →L[ℝ] ChartTriple) matrixActionMap
  have sm : ContDiffAt ℝ 1 Φ 0 := m.contDiffAt.comp (0:Mat)
    (PeriodChart.frame_smooth.of_le (by simp : (1:WithTop ℕ∞) ≤ ⊤))
  obtain ⟨δ,K,dp,kp,bd⟩ := compact_lip_near (isCompact_singleton (x:=(0:Mat)))
    (f:=Φ) (by intro x hx;rw [mem_singleton_iff.mp hx];exact sm)
  obtain ⟨J,b⟩ := (isCompact_closedBall (0:Labels) C).exists_bound_of_continuousOn
    scatter_smooth.continuous.continuousOn
  let H := max J 1
  have hp : 0 < H := lt_max_of_lt_right one_pos
  have ev : ∀ᶠ a : ℝ in 𝓝 0, a^4*H < δ :=
    ((continuous_id.pow 4).mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simpa using dp)
  obtain ⟨ε,ep,small⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨K*H,ε,mul_pos kp hp,ep,?_⟩
  intro a ha p cp
  have fit : a^4*H < δ := small (mem_ball_zero_iff.mpr (by
    rw [Real.norm_eq_abs,abs_of_pos ha.1];exact ha.2))
  let Z := (-(a^4)) • scatter p
  have z : ‖(0:Mat)-Z‖ ≤ a^4*H := by
    simp only [zero_sub,norm_neg,Z,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ha.1.le 4)]
    exact mul_le_mul_of_nonneg_left ((b p (mem_closedBall_zero_iff.mpr cp)).trans
      (le_max_left _ _)) (by positivity)
  have k := (bd 0 (mem_singleton _) Z (z.trans_lt fit)).trans (mul_le_mul_of_nonneg_left z kp.le)
  rw [norm_sub_rev (Φ 0) (Φ Z),show Φ 0 = ContinuousLinearMap.id ℝ ChartTriple from
    (congrArg matrixActionMap PeriodChart.frame_zero).trans matrixAct_one,
    mul_comm (a^4),←mul_assoc] at k
  exact k


theorem shift_weight (L : ℝ) (lp : 0 ≤ L) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ y : Resolved,
      L*a^4 ≤ J*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ) := by
  obtain ⟨D,dp,bd⟩ := RealGeometry.GaugeWeight.radius_upper
  refine ⟨L*D^(5/4:ℝ),by positivity,?_⟩
  intro a ha y
  have ap := ha.1
  have rp := ap.trans_le (radius_lower ap y)
  have e : a^4 ≤ a^(117/32:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ap ha.2 (by norm_num : (117/32:ℝ) ≤ 4)
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_assoc L,mul_comm (D^_)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul e
    (Real.rpow_le_rpow rp.le (bd ap ha.2 y) (by norm_num)) (by positivity) (by positivity)) lp

theorem prescribed_axis_bound (C : ℝ) :
    ∃ J ε : ℝ, 0 ≤ J ∧ 0 < ε ∧ ∀ a ∈ Ioo (0:ℝ) ε, ∀ p : Labels, ‖p‖ ≤ C →
    ∀ u ∈ ball (0:Labels) (1/2), ∀ y : Resolved,
    ‖matrixAct (normalizer a (p + preimageShift a p u)) - ContinuousLinearMap.id ℝ ChartTriple‖ ≤
      J*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ) := by
  obtain ⟨L,ε,lp,ep,bd⟩ := axis_shift_rate (C+1)
  obtain ⟨J,jp,wt⟩ := shift_weight L lp.le
  obtain ⟨r,_,rp,_,shift⟩ := PeriodChart.shifts (C:=C) one_pos
  refine ⟨J,min r (min ε 1),jp,lt_min rp (lt_min ep one_pos),?_⟩
  intro a ha p hp u hu y
  obtain ⟨ar,ae,al⟩ := (by simpa only [lt_min_iff] using ha.2 : a < r ∧ a < ε ∧ a < 1)
  have norm := mem_ball_zero_iff.mp (shift a ⟨ha.1,ar⟩ p hp u hu).1
  exact (bd a ⟨ha.1,ae⟩ _ ((norm_add_le _ _).trans (add_le_add hp norm.le))).trans
    (wt a ⟨ha.1,al.le⟩ y)

end Ricci5.Kummer.Forms.IndependentMarking
