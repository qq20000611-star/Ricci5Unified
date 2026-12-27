import Ricci5.KummerAreaGauge
import Ricci5.KummerAreaForcingSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The derivative of the Bianchi solution is taken in the weighted
second-order Hölder norm of the reference atlas. Both differentiated
terms are evaluated from the actual coefficient and forcing rows. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

set_option maxHeartbeats 1800000 in
theorem cut_area_gauge_variation {ν α : ℝ} (lo : 0 < ν) (hi : ν < 2)
    (ha : 0 < α) (hb : α < 1) :
    ∃ r δ C D : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < C ∧ 0 < D ∧
      ∀ P : BackgroundScale, SmallScale P r →
      ∃ p : Resolved → SchauderPatch, (∀ y, (p y).valid P y δ) ∧
      ∃ w : ℝ → WeightedC2 P p ν α δ,
        (∀ᶠ b in 𝓝 (1:ℝ), (∀ v : WeightedC2 P p ν α δ, RadialGaugeEquation b v ↔ v = w b) ∧
          ‖w b‖ ≤ C * P.a^(ν+1)) ∧
        DifferentiableAt ℝ w 1 ∧ ‖deriv w 1‖ ≤ D * P.a^(ν+1) ∧
        ∀ y, ∀ x ∈ ball (p y).center δ,
          roughOne (areaPath P p 1 y) ((p y).read P ν (WeightedC2.toForm (deriv w 1))) x =
            bianchiJetRows P p ν 1 1 y x -
              jetAction P p ν (areaJet P p 1) (WeightedC2.toForm (w 1)) y x := by
  obtain ⟨r,δ,B,N,hr,hd,le,hB,hN,sol⟩ := area_variation lo hi ha hb
  obtain ⟨s,C,hs,hC,source⟩ := area_forcing_smooth lo hi hd le ha hb
  have h0 := hC 0
  have h1 := hC 1
  refine ⟨min r s,δ,2*B*C 0,2*B*(C 1+N*(2*B*C 0)),lt_min hr hs,hd,le,
    by positivity,by positivity,?_⟩
  intro P small
  have red {a : ℝ} (h : min r s ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  obtain ⟨L,T,A,var,op,_⟩ := sol P (red (min_le_left _ _))
  obtain ⟨f,smooth,rows⟩ := source (red (min_le_right _ _)) L.valid_patch
  have hit : (1:ℝ) ∈ ball (1:ℝ) (1/2) := mem_ball_self (by norm_num)
  have hf : HasDerivAt f (deriv f 1) 1 :=
    ((smooth.contDiffAt (isOpen_ball.mem_nhds hit)).differentiableAt (by simp)).hasDerivAt
  have a := rows 0 1 hit
  have d := rows 1 1 hit
  rw [iteratedDeriv_zero] at a
  rw [iteratedDeriv_one] at d
  obtain ⟨_,eq,bound⟩ := var.solution_equation hf
  refine ⟨L.patch,L.valid_patch,fun b => T b (f b),?_,(var.solution_deriv hf).differentiableAt,?_,?_⟩
  · filter_upwards [var.solves,isOpen_ball.mem_nhds hit] with b h hb'
    have r0 := rows 0 b hb'
    rw [iteratedDeriv_zero] at r0
    constructor
    · intro v
      rw [← h.2]
      constructor
      · intro e y x hx
        exact (e y x hx).trans (r0.2 y x hx).symm
      · intro e y x hx
        exact (e y x hx).trans (r0.2 y x hx)
    · rw [mul_assoc (2*B)]
      exact ((T b).le_of_opNorm_le h.1 _).trans (mul_le_mul_of_nonneg_left r0.1 (by positivity))
  · apply bound.trans
    rw [mul_assoc (2*B) (C 1 + _),add_mul,mul_assoc N,mul_assoc (2*B) (C 0)]
    exact mul_le_mul_of_nonneg_left (add_le_add d.1 (mul_le_mul op
      (mul_le_mul_of_nonneg_left a.1 (by positivity)) (by positivity) hN.le)) (by positivity)
  · intro y x hx
    have e := eq y x hx
    rw [map_sub,SchauderPatch.read_sub,Pi.sub_apply,d.2 y x hx,var.action _ y x hx] at e
    exact e

end Ricci5.Kummer.RealGeometry
