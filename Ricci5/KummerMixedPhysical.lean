import Ricci5.KummerWeightedJetReading
import Ricci5.KummerMixedScalar
import Ricci5.KummerFrechetPhysical
import Ricci5.KummerControlRegular

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Mixed estimates in physical covector units. The constant for
changing chart scale to physical radius is uniform in both orders. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial GaugeWeight
set_option synthInstance.maxSize 8192
local instance mixPhys1 : NormedAddCommGroup FullJet := inferInstance
local instance mixPhys2 : NormedSpace ℝ FullJet := inferInstance

def physicalDerivative {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ : ℝ} (w : (Tip → ℝ) → WeightedC2 P p ν α δ)
    (u : Tip → ℝ) {n : ℕ} (d : Fin n → (Tip → ℝ)) (y : Resolved) (x : E) :=
  iteratedFDeriv ℝ n (fun t => (p y).unweighted P (WeightedC2.toForm (w t)) x) u d

set_option maxHeartbeats 3200000 in
theorem mixed_physical {ν α δ : ℝ} (lo : 0 < ν) (ha : 0 < α) (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {U : Set (Tip → ℝ)} {w : (Tip → ℝ) → WeightedC2 P p ν α δ}
      {u : Tip → ℝ} {y : Resolved} {s C : ℝ} {k n : ℕ},
      P.a ≤ 1 → (∀ y, (p y).valid P y δ) → IsOpen U →
      ContDiffOn ℝ (⊤ : ℕ∞) w U → u ∈ U → s < δ →
      Mixed (closedBall (p y).center s) α k u n
        (jetFamily (weightedRead y) w) (C * P.a^(ν+1)) →
      ∀ d : Fin n → (Tip → ℝ), (∀ i, ‖d i‖ ≤ 1) →
      ContDiffOn ℝ (k+2 : ℕ) (physicalDerivative w u d y) (ball (p y).center s) ∧
      Control (closedBall (p y).center s) α k (fullJet (physicalDerivative w u d y))
        (K*C*P.a^(ν+1)/(radiusAt P.a y)^ν) := by
  obtain ⟨K,hk,up⟩ := SchauderPatch.uniform_scale hd
  refine ⟨K^ν,Real.rpow_pos_of_pos hk _,?_⟩
  intro P p U w u y s C k n pa valid op hw hit hs ctrl d unit
  let v := iteratedFDeriv ℝ n w u d
  let c := ((p y).scale P ^ ν)⁻¹
  have hp := Real.rpow_pos_of_pos (valid y).scale_pos ν
  have localEq (x) (hx : x ∈ ball (p y).center δ) :
      physicalDerivative w u d y =ᶠ[𝓝 x] c • weightedRead y v := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    unfold physicalDerivative weightedRead
    rw [frechet_unweighted_iterated valid op hw n hit d y hz,SchauderPatch.read_as_smul]
    simp only [Pi.smul_apply,c,smul_smul,inv_mul_cancel₀ hp.ne',one_smul,v]
  have bound := weighted_mixed_eval hd hs (hw.contDiffAt (op.mem_nhds hit)) ctrl d unit
  have rate : ‖c‖ ≤ K^ν/(radiusAt P.a y)^ν := by
    have hr := P.ha.trans_le (radius_lower P.ha y)
    have pow := Real.rpow_le_rpow hr.le (up P pa y _ (valid y)) lo.le
    rw [Real.mul_rpow hk.le (valid y).scale_pos.le] at pow
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_eq_one_div,
      div_le_div_iff₀ hp (Real.rpow_pos_of_pos hr _),one_mul]
    exact pow
  have ctrl' : Control (closedBall (p y).center s) α k (fullJet (physicalDerivative w u d y))
      (K^ν*C*P.a^(ν+1)/(radiusAt P.a y)^ν) := by
    apply ((bound.scalar rate).mono (Subset.refl _) (le_of_eq (by ring))).congr
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hs hx)] with z hz
    have germ := localEq z hz
    rw [show (c • fullJet (weightedRead y v)) z =
      fullJet (c • weightedRead y v) z from (fullJet_smul_at _ _ _).symm]
    exact Prod.ext germ.eq_of_nhds (Prod.ext germ.fderiv_eq germ.fderiv.fderiv_eq)
  refine ⟨ctrl'.jet_regular ha ?_,ctrl'⟩
  intro x hx
  have hx' := ball_subset_ball hs.le hx
  exact (show ContDiffAt ℝ 2 (c • weightedRead y v) x from
    contDiffAt_const.smul (v.patch_regular y hx')).congr_of_eventuallyEq (localEq x hx')

end Ricci5.Kummer.RealGeometry
