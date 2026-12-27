import Ricci5.KummerCoreArithmetic
import Ricci5.KummerShiftRate
import Ricci5.KummerEulerPf

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Pullback along every actual Euler tangent, using the smooth scalar on the resolution. -/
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


open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms EHBolt

theorem euler_radius {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a) :
    (x 0)^4 = a^4 + (radiusSq (eulerPoint a x))^2 := by
  rw [show (radiusSq (eulerPoint a x))^2 = fibreSquare (eulerPoint a x) from radiusSq_square _, euler_fibreSquare hx, discRoot,
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hx.1.le 4))]
  ring

theorem euler_inside {x : Space4} (P : BackgroundScale) (hx : x ∈ EguchiHanson.chart P.a)
    (hs : (x 0)^4 - P.a^4 < P.S^2) : eulerPoint P.a x ∈ affineDomain := by
  change radiusSq (eulerPoint P.a x) < coreRadius^2
  have lt : radiusSq (eulerPoint P.a x) < P.S := by
    by_contra! le
    linarith only [euler_radius P.ha hx, hs, pow_le_pow_left₀ P.hS.le le 2]
  have e : (coreRadius/2)^2 < coreRadius^2 := by core_bound
  exact lt.trans ((by linarith [P.hS] : P.S < 2*P.S).trans (P.fit.trans e))

theorem shifted_euler_differential {k A R a : ℝ} (ha : 0 < a) (hA : a ≤ A)
    (sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (shiftedCut k A R))
    (b : Tip) (side : Bool) {x : Space4} (hx : x ∈ EguchiHanson.chart a)
    (hy : eulerPoint a x ∈ affineDomain) (v : Space4) :
    let F := (ChartIndex.cap b side).atParam ⟨eulerPoint a x,hy⟩
    fderiv ℝ (inCoordinates F (shiftedCut k A R)) (eulerPoint a x) (eulerTangent a x v) =
      deriv (trimPower (clipLevel k R) (A^4-a^4)) (x 0) * v 0 := by
  intro F
  let γ := fun t : ℝ => x+t • v
  let E := fun t => eulerPoint a (γ t)
  have ev : γ 0 = x := by simp [γ]
  have ed : HasDerivAt E (eulerTangent a x v) 0 := eulerPoint_line ha hx v
  have e0 : E 0 = eulerPoint a x := by simp [E,ev]
  have hs : DifferentiableAt ℝ (inCoordinates F (shiftedCut k A R)) (eulerPoint a x) :=
    (smooth_inCoordinates sm F).differentiableAt (by simp)
  have left := hs.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ed e0.symm
  have hγ : Continuous γ := by unfold γ; fun_prop
  have he : inCoordinates F (shiftedCut k A R) ∘ E =ᶠ[𝓝 (0:ℝ)]
      fun t => trimPower (clipLevel k R) (A^4-a^4) (γ t 0) := by
    filter_upwards [ed.continuousAt.preimage_mem_nhds (affineDomain_open.mem_nhds
      (e0.symm ▸ hy : E 0 ∈ affineDomain)),
      hγ.continuousAt.preimage_mem_nhds ((isOpen_chart a).mem_nhds (ev.symm ▸ hx : γ 0 ∈ EguchiHanson.chart a))]
      with t ht htx
    let p : affineDomain := ⟨E t,ht⟩
    let : Nonempty (ChartIndex.cap b side).domain := ⟨p⟩
    have hp : F.chart.symm (E t) = chartParam b side p :=
      (ChartIndex.cap b side).chart_symm_param p
    rw [Function.comp_apply,inCoordinates,Function.comp_apply,hp]
    exact (shifted_chart (ha.trans_le hA) k R a _ b side p (euler_radius ha htx)).2
  have dd : DifferentiableAt ℝ (trimPower (clipLevel k R) (A^4-a^4)) (x 0) :=
    (Radial.slopeCut_deriv _ _).differentiableAt.comp _
      (Link.Mode.power_deriv (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hA 4)) (ha.trans hx.1)).differentiableAt
  have dγ : HasDerivAt (fun t => γ t 0) (v 0) (0:ℝ) := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).mul_const (v 0)).const_add (x 0))
  have dr := dd.hasDerivAt.comp_of_eq (0:ℝ) dγ (by simp [γ])
  exact (left.congr_of_eventuallyEq he.symm).unique dr

end Ricci5.Kummer.Forms.IndependentMarking
