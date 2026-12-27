import Ricci5.KummerTriplePeriods
import Ricci5.EguchiHansonBoltVariation
import Ricci5.KummerUniformCoercivity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Simultaneous radial variation of the sixteen exceptional periods in
the cutoff background. The differentiable surface, affine coordinates
and outer cutoff stay fixed as the physical cap scale varies. -/
noncomputable section
open Metric Filter Topology MeasureTheory
open scoped Manifold Quaternion
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Concentration

/-- Use the unchanged background outside the admissible parameter set.
Only the open interval of admissible parameters enters the derivatives. -/
def capScaleChange (P : BackgroundScale) (b : ℝ) : BackgroundScale := by
  classical
  exact if h : 0 < b ∧ (P.a*b)^4 * cutoffDerivativeBound < 2*P.S^2 then
    ⟨P.a*b, P.S, mul_pos P.ha h.1, P.hS, P.fit, h.2⟩ else P

theorem capScaleChange_S (P : BackgroundScale) (b : ℝ) :
    (capScaleChange P b).S = P.S := by
  unfold capScaleChange
  split <;> rfl

theorem capScaleChange_one (P : BackgroundScale) : capScaleChange P 1 = P := by
  unfold capScaleChange
  rw [dite_eq_left (show (0:ℝ) < 1 ∧ (P.a*1)^4 * cutoffDerivativeBound < 2*P.S^2 from
    ⟨one_pos, by simpa only [mul_one] using P.small⟩)]
  simp

def capScaleThreshold : ℝ := 1 / (4 * (cutoffDerivativeBound + 1))

theorem capScaleThreshold_pos : 0 < capScaleThreshold := by
  have h := cutoffDerivativeBound_spec.1
  unfold capScaleThreshold
  positivity

theorem capScaleChange_a_open {P : BackgroundScale} {b : ℝ}
    (hP : SmallScale P capScaleThreshold) (hb : b ∈ ball (1:ℝ) 1) :
    (capScaleChange P b).a = P.a * b := by
  rw [mem_ball,Real.dist_eq,abs_lt] at hb
  have bp : 0 < b := by linarith only [hb.1]
  have b2 : b^2 ≤ 2^2 := pow_le_pow_left₀ bp.le (by linarith only [hb.2]) _
  have hC := cutoffDerivativeBound_spec.1
  have h := (lt_div_iff₀ (by positivity : 0 < 4*(cutoffDerivativeBound + 1))).mp hP.2.2
  rw [div_mul_eq_mul_div,div_lt_iff₀ P.hS,one_mul] at h
  have ub : (P.a*b)^2*(cutoffDerivativeBound + 1) < P.S := by
    calc
      _ = P.a^2*(b^2*(cutoffDerivativeBound + 1)) := by ring
      _ ≤ P.a^2*(4*(cutoffDerivativeBound + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (by norm_num at b2; exact b2) (by positivity)
      _ < _ := h
  have h₁ : (P.a*b)^2 < P.S := by
    linarith only [ub,mul_nonneg (sq_nonneg (P.a*b)) hC]
  have h₂ : (P.a*b)^2*cutoffDerivativeBound < P.S := by
    linarith only [ub,sq_nonneg (P.a*b)]
  have ok : (P.a*b)^4*cutoffDerivativeBound < 2*P.S^2 := by
    calc
      _ = (P.a*b)^2*((P.a*b)^2*cutoffDerivativeBound) := by ring
      _ < P.S*P.S := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h₁.le h₂
        (mul_nonneg (sq_nonneg _) hC) P.hS
      _ < _ := by nlinarith only [sq_pos_of_pos P.hS]
  unfold capScaleChange
  rw [dite_eq_left ⟨bp,ok⟩]

theorem capScaleChange_a {P : BackgroundScale} {b : ℝ}
    (hP : SmallScale P capScaleThreshold) (hb : b ∈ closedBall (1:ℝ) (1/2)) :
    (capScaleChange P b).a = P.a * b :=
  capScaleChange_a_open hP (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) hb)

/-- The pulled-back metric coefficient on the actual exceptional line. -/
def capAreaDensity (P : BackgroundScale) (tip : Tip) (side : Bool) (b : ℝ) (s : ℂ) : ℝ :=
  (capScaleChange P b).energy (exceptionalLine tip side s)
    (mfderiv 𝓘(ℂ) complexModel (exceptionalLine tip side) s (1:ℂ))

def capAreaPeriod (P : BackgroundScale) (tip : Tip) (side : Bool) (b : ℝ) : ℝ :=
  ∫ s : ℂ, capAreaDensity P tip side b s

variable {P : BackgroundScale} {b : ℝ}

theorem cap_area_period (hP : SmallScale P capScaleThreshold) (hb : b ∈ ball (1:ℝ) 1)
    (tip : Tip) (side : Bool) :
    capAreaPeriod P tip side b = Real.pi * (P.a * b)^2 := by
  unfold capAreaPeriod capAreaDensity
  rw [exceptionalLine_integrated_area,capScaleChange_a_open hP hb]

theorem cap_area_period_derivative (hP : SmallScale P capScaleThreshold)
    (hb : b ∈ ball (1:ℝ) 1) (tip : Tip) (side : Bool) :
    HasDerivAt (capAreaPeriod P tip side) (2*Real.pi*P.a^2*b) b := by
  have d : HasDerivAt (fun t : ℝ => Real.pi * (P.a*t)^2) (2*Real.pi*P.a^2*b) b := by
    apply ((((hasDerivAt_id' b).const_mul P.a).pow 2).const_mul Real.pi).congr_deriv
    norm_num
    ring
  apply d.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hb] with t ht
  exact cap_area_period hP ht tip side

theorem cap_area_period_nonzero (hP : SmallScale P capScaleThreshold)
    (tip : Tip) (side : Bool) :
    deriv (capAreaPeriod P tip side) 1 = 2*Real.pi*P.a^2 ∧
    0 < deriv (capAreaPeriod P tip side) 1 := by
  rw [(cap_area_period_derivative hP (mem_ball_self one_pos) tip side).deriv,mul_one]
  exact ⟨rfl,mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos P.ha)⟩

/-- The actual derivative agrees pointwise with the Eguchi--Hanson
bolt tensor evaluated on the unit affine tangent. -/
theorem cap_area_density_derivative (hP : SmallScale P capScaleThreshold)
    (hb : b ∈ ball (1:ℝ) 1) (tip : Tip) (side : Bool) (s : ℂ) :
    HasDerivAt (fun t => capAreaDensity P tip side t s)
      ((2*P.a^2*b)*EHBolt.variation ((P.a*b)^2) (s,0) (1,0)) b := by
  have pos : 0 < P.a*b := by
    rw [← capScaleChange_a_open hP hb]
    exact (capScaleChange P b).ha
  rw [EHBolt.bolt_value (sq_pos_of_pos pos)]
  have d : HasDerivAt (fun t : ℝ => (P.a*t)^2/(CapMetric.weight s)^2)
      ((2*P.a^2*b)*(Complex.normSq 1/(CapMetric.weight s)^2)) b := by
    apply ((((hasDerivAt_id' b).const_mul P.a).pow 2).div_const ((CapMetric.weight s)^2)).congr_deriv
    norm_num
    ring
  apply d.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hb] with t ht
  rw [capAreaDensity,exceptionalLine_length,capScaleChange_a_open hP ht,map_one,mul_one]

/-- Both sides are calculated exactly, with no assumption permitting
differentiation under the integral sign. -/
theorem cap_area_integral_derivative (hP : SmallScale P capScaleThreshold)
    (hb : b ∈ ball (1:ℝ) 1) (tip : Tip) (side : Bool) :
    deriv (capAreaPeriod P tip side) b =
      ∫ s : ℂ, deriv (fun t => capAreaDensity P tip side t s) b := by
  have pos : 0 < P.a*b := by
    rw [← capScaleChange_a_open hP hb]
    exact (capScaleChange P b).ha
  simp only [(cap_area_period_derivative hP hb tip side).deriv,
    fun s => (cap_area_density_derivative hP hb tip side s).deriv,
    integral_const_mul,EHBolt.bolt_period (sq_pos_of_pos pos)]
  ring

open PeriodFrame

/-- All three rotated periods have the same relative radial factor,
for either affine parametrization of every exceptional component. -/
theorem cap_rotated_period (hP : SmallScale P capScaleThreshold)
    (hb : b ∈ ball (1:ℝ) 1) {p : Period} (hp : 0 < horizontal p)
    (tip : Tip) (side : Bool) (j : Fin 3) :
    (∫ s : ℂ, Forms.boltDensity (capScaleChange P b)
      (star (PeriodFrame.lift p)*Forms.component j*PeriodFrame.lift p) tip side s) =
      p j / magnitude p * capAreaPeriod P tip side b := by
  rw [Forms.rotated_bolt_integral _ hp,cap_area_period hP hb,capScaleChange_a_open hP hb]

theorem cap_rotated_period_derivative (hP : SmallScale P capScaleThreshold)
    (hb : b ∈ ball (1:ℝ) 1) {p : Period} (hp : 0 < horizontal p)
    (tip : Tip) (side : Bool) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => ∫ s : ℂ, Forms.boltDensity (capScaleChange P t)
      (star (PeriodFrame.lift p)*Forms.component j*PeriodFrame.lift p) tip side s)
      (p j / magnitude p * (2*Real.pi*P.a^2*b)) b := by
  apply ((cap_area_period_derivative hP hb tip side).const_mul (p j / magnitude p)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hb] with t ht
  exact cap_rotated_period hP ht hp tip side j

/-- On a fixed relative interval the change b = sqrt(1+u/π) gives
the additive period coordinate πa² + a²u from the radial line of B1. -/
theorem cap_relative_period (hP : SmallScale P capScaleThreshold)
    {u : ℝ} (hu : u ∈ closedBall (0:ℝ) (Real.pi/2)) (tip : Tip) (side : Bool) :
    let b := Real.sqrt (1 + u / Real.pi)
    b ∈ closedBall (1:ℝ) (1/2) ∧
      capAreaPeriod P tip side b = capAreaPeriod P tip side 1 + P.a^2*u := by
  rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_le] at hu
  have lo : -(1/2) ≤ u / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith only [hu.1])
  have hi : u / Real.pi ≤ 1/2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith only [hu.2])
  let t := Real.sqrt (1 + u / Real.pi)
  have ht : t^2 = 1 + u / Real.pi := Real.sq_sqrt (by linarith only [lo])
  have hn : 0 ≤ t := Real.sqrt_nonneg _
  have tb : t ∈ closedBall (1:ℝ) (1/2) := by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    constructor <;> nlinarith only [lo,hi,ht,hn]
  refine ⟨tb,?_⟩
  rw [cap_area_period hP (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 1) tb),
    cap_area_period hP (mem_ball_self one_pos),mul_pow,ht]
  field_simp [Real.pi_ne_zero]

end Ricci5.Kummer.RealGeometry
