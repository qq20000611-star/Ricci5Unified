import Ricci5.EguchiHansonDilationVolume
import Ricci5.EguchiHansonMetricInverse

/-! A physical moment uses a^{-4} times the metric measure. This
cancels the Jacobian of the radial scaling exactly. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments

open Ricci5.Kummer.Radial

theorem distance_scale (a : ℝ) (x : OpenChart) :
    distanceR a x=a*distanceR 1 x := by
  unfold distanceR radial
  ring

theorem mode_scale (ha : 0<a) (i) : modeField a i=modeField 1 i := by
  funext x
  have e : a/distanceR a x=1/distanceR 1 x := by
    rw [distance_scale]
    field_simp
  unfold modeField periodQuaternion
  unfold distanceR at e
  rw [e]

theorem normalized_integral (ha : 0<a) (h1 : 0<(1:ℝ)) (f : OpenChart → ℝ) :
    (a^4)⁻¹*(∫ x, f x ∂chartVol ha)=∫ x, f x ∂chartVol h1 := by
  rw [chart_scale ha h1,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

def momentCut (a R : ℝ) (x : OpenChart) := (innerTest a R).val (distanceR a x)

theorem cut_range (ha : 0<a) (R : ℝ) (x : OpenChart) : momentCut a R x∈Icc 0 1 :=
  (innerTest a R).range _ (distanceR_gt ha x)

theorem cut_meas (a R : ℝ) : Measurable (momentCut a R) :=
  (innerTest a R).measurable.comp (distanceR_meas a)

theorem cut_vanish (a : ℝ) {R : ℝ} (hR : 0<R) (x : OpenChart) (h : R≤distanceR a x) :
    momentCut a R x=0 := cutoff_outer ((le_div_iff₀ hR).mpr (by linarith))

theorem cut_eventually {b R : ℕ → ℝ} (p : ∀ n,0<b n)
    (h : Tendsto (fun n => R n/b n) atTop atTop) (x : OpenChart) :
    ∀ᶠ n in atTop, momentCut (b n) (R n) x=1 := by
  filter_upwards [h.eventually (eventually_ge_atTop (2*distanceR 1 x))] with n m
  have e := (le_div_iff₀ (p n)).mp m
  have v : 0<distanceR 1 x := lt_trans (by norm_num : (0:ℝ)<1) (distanceR_gt (by norm_num) x)
  have r : 0<R n := lt_of_lt_of_le (by have := p n; positivity) e
  apply cutoff_inner
  rw [distance_scale]
  exact (div_le_one r).mpr (by linarith only [e])

def physicalMoment (ha : 0<a) (R : ℝ) (J : OpenChart → ℝ) (Z U : OpenChart → Columns) :=
  (a^4)⁻¹*(∫ x, momentCut a R x*J x*⟪Z x,U x⟫ ∂chartVol ha)

theorem scaled_pairing (ha : 0<a) (h1 : 0<(1:ℝ)) (R A : ℝ) (J : OpenChart → ℝ)
    (Z U : OpenChart → Columns) :
    (∫ x, ⟪(momentCut a R x*J x) • Z x,A • U x⟫ ∂chartVol h1)=
      A*physicalMoment ha R J Z U := by
  rw [physicalMoment,normalized_integral ha h1,←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [real_inner_smul_left,real_inner_smul_right]
  ring

end Ricci5.EguchiHanson.Link
