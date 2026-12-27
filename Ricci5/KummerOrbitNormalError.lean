import Ricci5.KummerOrbitFieldMassLocal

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

set_option synthInstance.maxHeartbeats 500000
local instance instNormalErrorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst

theorem normal_error_uniform {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (C D K : ℝ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ z : ScaleChart d D, z.p = relativePeriod (R^8) p v →
      ∀ {q E H : ℝ} {u : ℕ → SmoothPotentialTriple},
      z.M.PointwiseSolution z.A (R^8) K q E H u →
      (∀ n, z.M.WeightedEnergyBall (R^8) K (u n)) →
      ∀ {g Z P Q}, z.M.GlobalModeData z.A u g Z P Q → ∀ b, ∀ ρ < (1:ℝ)/2,
      (z.r*z.t)^2 * normalErrorMass z b (Q b) ρ ≤ L * (R^8)^4 := by
  obtain ⟨G,gp,ctrl⟩ := ScaleChart.normal_error_mass hd D
  obtain ⟨ε,ep,cmp⟩ := comparison_uniform hc C
  obtain ⟨δ,L,dp,lp,err⟩ := comparison_error_uniform hc C K
  obtain ⟨η,op,sm⟩ := gain_small |K| 1 (by norm_num : (0:ℝ) < 1/8)
  let B := Real.pi * (shiftFactor c C)^2
  refine ⟨min ε (min δ η),G * (L + 8 * (3*B^2)),lt_min ep (lt_min dp op),by positivity,?_⟩
  intro R hr p v band hv z eq q E H u sol stay g Z P Q data b ρ hp
  obtain ⟨rp,hε,hδ,hη⟩ : 0 < R ∧ R < ε ∧ R < δ ∧ R < η := by
    simpa only [mem_Ioo,lt_min_iff] using hr
  have r := z.h
  have hn := z.hn
  rw [eq] at r hn
  have small : |K * gain (R^8)| ≤ 1/8 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ gain (R^8) from Real.rpow_nonneg (by positivity) _)]
    exact (sm R ⟨rp,hη⟩).1.le
  have hs := (cmp R ⟨rp,hε⟩ band hv r b).1
  obtain ⟨i,le⟩ := err R ⟨rp,hδ⟩ band hv r z.det sol hn stay data b
  have m : rowSquare (z.M.seedMoment z.A u b) ≤ 3 * B^2 * (R^8)^4 := by
    apply (data.moment_sq sol rp z.h z.det z.hn stay b).trans
    have l := pow_le_pow_left₀ (z.M.tip b).scale.ha.le (scale_strip hc rp band hv r b).1 2
    have a := mul_le_mul_of_nonneg_left l Real.pi_pos.le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by unfold B;ring)
  apply (ctrl z rp sol small data b hs i ρ hp).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ gp.le
  linarith only [le,m]

theorem normal_error_scale {c d θ : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 < θ) (C D K : ℝ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ z : ScaleChart d D, z.p = relativePeriod (R^8) p v → z.a = R^8 → z.width θ →
      ∀ {q E H : ℝ} {u : ℕ → SmoothPotentialTriple},
      z.M.PointwiseSolution z.A (R^8) K q E H u →
      (∀ n, z.M.WeightedEnergyBall (R^8) K (u n)) →
      ∀ {g Z P Q}, z.M.GlobalModeData z.A u g Z P Q → ∀ b, ∀ ρ < (1:ℝ)/2,
      normalErrorMass z b (Q b) ρ ≤ L * (z.a^2 / (radiusAt z.a z.y)^2)^2 := by
  obtain ⟨ε,L,ep,lp,bd⟩ := normal_error_uniform hc hd C D K
  refine ⟨ε,L/θ^4,ep,by positivity,?_⟩
  intro R hr p v band hv z eq ea wide q E H u sol stay g Z P Q data b ρ hp
  have nn : 0 ≤ normalErrorMass z b (Q b) ρ := integral_nonneg fun _ => sq_nonneg _
  have l := (mul_le_mul_of_nonneg_right wide nn).trans (bd R hr band hv z eq sol stay data b ρ hp)
  have rp := z.ha.trans_le (radius_lower z.ha z.y)
  apply le_of_mul_le_mul_left _ (show 0 < θ^4 * radiusAt z.a z.y^4 by positivity)
  rw [←ea] at l
  exact l.trans_eq (by field_simp)

end Ricci5.Kummer.Forms.IndependentMarking
