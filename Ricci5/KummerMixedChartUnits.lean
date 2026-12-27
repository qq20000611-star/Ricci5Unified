import Ricci5.KummerWeightedJetReading
import Ricci5.KummerMixedScalar
import Ricci5.KummerChartGaugeBound

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Convert the entire second jet to the units of the scaled chart
before applying the inverse metric or the covariant derivative. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer
open Schauder Schauder.SecondOrder Spatial

theorem Spatial.Mixed.fixed_smul {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set E} {α A : ℝ}
    {u : X} {f : E → X → Y} {k n : ℕ} (h : Mixed S α k u n f A) (c : ℝ) :
    Mixed S α k u n (fun x p => c • f x p) (‖c‖*A) := by
  induction n generalizing f with
  | zero =>
    refine ⟨?_,h.base.scalar (c:=c) le_rfl⟩
    intro x hx
    filter_upwards [h.smooth x hx] with y hy
    exact contDiffAt_const.smul hy
  | succ m ih =>
    refine ⟨?_,h.base.scalar (c:=c) le_rfl,?_⟩
    · intro x hx
      filter_upwards [h.smooth x hx] with y hy
      exact contDiffAt_const.smul hy
    intro d hd
    have eq : pd d (fun x p => c • f x p) = fun x p => c • pd d f x p := by
      funext x p
      change fderiv ℝ (c • f x) p d = _
      rw [fderiv_const_smul_field]
      rfl
    rw [eq]
    exact ih (h.step hd)

namespace RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open GaugeWeight
set_option synthInstance.maxSize 8192
local instance mcu1 : NormedAddCommGroup FullJet := inferInstance
local instance mcu2 : NormedSpace ℝ FullJet := inferInstance

set_option maxHeartbeats 2000000 in
theorem mixed_chart_units {ν α δ : ℝ} (lo : 0 < ν) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {w : (Tip → ℝ) → WeightedC2 P p ν α δ}
      {u : Tip → ℝ} {y : Resolved} {s C : ℝ} {k n : ℕ},
      P.a ≤ 1 → (p y).valid P y δ →
      Mixed (closedBall (p y).center s) α k u n
        (jetFamily (weightedRead y) w) (C * P.a^(ν+1)) →
      Mixed (closedBall (p y).center s) α k u n
        (fun x v => fullJet (chartGauge (w v) y) x)
        (K*C*(P.a/radiusAt P.a y)^(ν+1)) := by
  obtain ⟨K,hk,scale⟩ := SchauderPatch.uniform_scale hd
  refine ⟨K^(ν+1),Real.rpow_pos_of_pos hk _,?_⟩
  intro P p w u y s C k n hp valid ctrl
  have ht := valid.scale_pos
  have hr := P.ha.trans_le (radius_lower P.ha y)
  have pow := Real.rpow_le_rpow hr.le (scale P hp y _ valid) (show 0 ≤ ν+1 by positivity)
  rw [Real.mul_rpow hk.le ht.le] at pow
  have b := ctrl.fixed_smul ((p y).scale P ^ (ν+1))⁻¹
  simp only [chartGauge,fullJet_smul_at]
  apply b.mono (Subset.refl _)
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos ht _)),← div_eq_inv_mul,
    Real.div_rpow P.ha.le hr.le,← mul_div_assoc,div_le_div_iff₀
      (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos hr _)]
  exact (mul_le_mul_of_nonneg_left pow ctrl.base.base.nn).trans_eq (by ring)

end RealGeometry
end Ricci5.Kummer
