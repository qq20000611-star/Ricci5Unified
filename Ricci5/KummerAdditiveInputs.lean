import Ricci5.KummerAdditiveMetric
import Ricci5.KummerInitialBounds
import Ricci5.KummerBalanceVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform control of the actual input to the independent cap charts
after prescribing both total volume and all exceptional areas. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Concentration

def additiveInput (m : ℝ) (P : BackgroundScale) (u : Tip → ℝ) :=
  balanceMap P (areaInput m P u)

def additiveScales (m : ℝ) (P : BackgroundScale) (u : Tip → ℝ) :=
  areaCoordinate ∘ additiveInput m P u

def additiveFactor (m : ℝ) (P : BackgroundScale) (u : Tip → ℝ) :=
  Real.sqrt (m / markedVolume P (additiveInput m P u))

theorem additiveFactor_pos {m : ℝ} (hm : 0 < m) (P : BackgroundScale) (u : Tip → ℝ) :
    0 < additiveFactor m P u := Real.sqrt_pos.mpr (div_pos hm (markedVolume_pos P _))

theorem additive_inputs {m η : ℝ} (hm : 0 < m) (hη : 0 < η) :
    ∃ r ρ c C : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < c ∧ 0 < C ∧
    ∀ P : BackgroundScale, SmallScale P r → ∀ u ∈ ball (0:Tip → ℝ) ρ,
      u ∈ ball (0:Tip → ℝ) (initialFactor m P * (Real.pi/8)) ∧
      additiveScales m P u ∈ closedBall (1:Tip → ℝ) η ∧
      (∀ t, additiveScales m P u t ∈ ball (1:ℝ) (1/2)) ∧
      c ≤ additiveFactor m P u ∧ additiveFactor m P u ≤ C := by
  obtain ⟨r,c,C,hr,hc,hC,get⟩ := initial_uniform_bounds hm
  let d := min (Real.pi/8) (min η (1/2) / 10)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min r capScaleThreshold,c*d,7/8*c,9/8*C,
    lt_min hr capScaleThreshold_pos,mul_pos hc hd,by positivity,by positivity,?_⟩
  intro P sm u hu
  have red {z : ℝ} (h : min r capScaleThreshold ≤ z) : SmallScale P z :=
    ⟨sm.1.trans_le h,sm.2.1.trans_le h,sm.2.2.trans_le h⟩
  obtain ⟨lo,hi⟩ := get P (red (min_le_left _ _))
  have pos := initialFactor_pos hm P
  have h := (mem_ball.mp hu).trans_le (mul_le_mul_of_nonneg_right lo hd.le)
  have hit : u ∈ ball (0:Tip → ℝ) (initialFactor m P * (Real.pi/8)) :=
    mem_ball.mpr (h.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) pos.le))
  have small := areaInput_mem hm (ball_subset_closedBall hit)
  have norm : ‖areaInput m P u‖ < d := by
    rw [areaInput,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_lt_iff₀ pos]
    rwa [dist_zero_right] at h
  have size : ‖additiveInput m P u‖ < min η (1/2) := by
    apply (balanceMap_size P small).trans_lt
    linarith only [norm.trans_le (show d ≤ min η (1/2) / 10 from min_le_right _ _)]
  have point (b : Tip) : dist (additiveScales m P u b) 1 < min η (1/2) := by
    have mem := marked_param_mem (balanceMap_mem P small) b
    rw [Real.dist_eq]
    exact (areaCoordinate_lipschitz_zero mem).trans_lt ((norm_le_pi_norm (additiveInput m P u) b).trans_lt size)
  have low := (balance_bounds P small).1
  have up := (balance_bounds P small).2
  have eq : additiveFactor m P u = balanceRoot P (areaInput m P u) * initialFactor m P :=
    balanced_factor m (red (min_le_right _ _)) small
  refine ⟨hit,?_,fun b => mem_ball.mpr ((point b).trans_le (min_le_right _ _)),?_⟩
  · rw [mem_closedBall,dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hη.le).mpr fun b => by
      simpa only [Pi.sub_apply,Pi.one_apply,dist_eq_norm] using
        (point b).le.trans (min_le_left _ _)
  · rw [eq]
    exact ⟨mul_le_mul low lo hc.le (balanceRoot_pos P small).le,
      mul_le_mul up hi pos.le (by norm_num)⟩

end Ricci5.Kummer.RealGeometry
