import Ricci5.KummerOppositeChart
import Ricci5.KummerOppositeFrame
import Ricci5.KummerPointBuffer
import Ricci5.KummerConfinement
import Ricci5.KummerConfinementChart
import Ricci5.KummerModelVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Confinement prevents a pole in the opposite affine coordinate.
A Schwarz estimate controls the pulled covector even for arbitrarily
large source coordinates. Only the target center is bounded. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem opposite_bounds {δ : ℝ} (hd : 0 < δ) :
    ∃ θ M : ℝ, 0 < θ ∧ 0 < M ∧ ∀ {p : C2} {h : ℝ} {x z : E},
      0 < h → h ≤ 1 → h ≤ capTestRadius p → x ∈ closedBall (0:E) h →
      (CenteredCap.location p x).1 ≠ 0 →
      ‖coord (affineChange (CenteredCap.location p x))‖ ≤ δ⁻¹ →
      ‖x-z‖ < θ*h → (CenteredCap.location p z).1 ≠ 0 ∧ ‖oppositeDual p x‖ ≤ M ∧
      h*‖oppositeDual p x - oppositeDual p z‖ ≤ M*‖x-z‖ ∧
      h*‖coord (affineChange (CenteredCap.location p x)) -
        coord (affineChange (CenteredCap.location p z))‖ ≤ M*‖x-z‖ := by
  let R := coord.symm.toContinuousLinearMap
  let A := ‖R‖ * δ⁻¹
  let B := A + 2
  have hb : 0 < B := by unfold B A; positivity
  obtain ⟨M,hm,bound⟩ := opposite_frame_bound hb
  let ρ := min 1 (1/M)
  have hr : 0 < ρ := lt_min one_pos (by positivity)
  obtain ⟨θ,K,ht,hk,est⟩ := model_variation hr hm
  refine ⟨θ,K,ht,hk,?_⟩
  intro p h x z hh one small hx nx bd close
  let X := ComplexChart.physical x
  let U : Set C2 := {y | (CenteredCap.point p y).1 ≠ 0}
  have cp : Continuous (CenteredCap.point p) :=
    continuous_iff_continuousAt.mpr fun y => (model_point_deriv p y).continuousAt
  have hu : IsOpen U := isOpen_ne_fun cp.fst continuous_const
  have hc : ContinuousOn (across p) U :=
    fun _ hn => (across_deriv hn).continuousAt.continuousWithinAt
  have center : ‖across p X‖ ≤ A := by
    have a := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left bd (norm_nonneg R))
    simpa only [R,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using! a
  have rad : ρ*h ≤ h := mul_le_of_le_one_left hh.le (min_le_left _ _)
  have buf : ‖across p X‖ + M * (ρ*h) < B := by
    have e : M * (ρ*h) ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hr.le one) hm.le).trans
      exact (le_div_iff₀' hm).mp (min_le_right _ _)
    unfold B
    linarith
  have computed (y : C2) (hy : y ∈ ball X (ρ*h)) (nz : y ∈ U) (hyB : ‖across p y‖ < B) :
      ‖(HodgeOverlap.transition (CenteredCap.point p y)).tangent.comp
        (CenteredCap.adapted p).tangent‖ ≤ M ∧ ‖acrossDual p y‖ ≤ M := by
    obtain ⟨t,ht,e⟩ := point_buffer hx (ball_subset_ball rad hy)
    subst y
    exact bound small ht nz hyB.le
  have stay : ∀ y ∈ ball X (ρ*h), y ∈ U ∧ ‖across p y‖ < B := by
    refine local_confinement hu hc nx (center.trans_lt (by unfold B; linarith))
      hm.le (mul_pos hr hh) buf (isClosed_affine_sublevel cp B) ?_
    intro y hy nz hB
    have d := (across_deriv nz).restrictScalars ℝ
    rw [d.fderiv]
    exact ⟨d.differentiableAt,by simpa using (computed y hy nz hB).1⟩
  obtain ⟨mem,applyEst⟩ := est hh one close
  refine ⟨(stay _ mem).1,applyEst (across p) (acrossDual p) ?_⟩
  intro y hy
  obtain ⟨nz,hB⟩ := stay y hy
  have d := across_deriv nz
  obtain ⟨tgt,src⟩ := computed y hy nz hB
  rw [d.fderiv]
  exact ⟨d.differentiableAt,tgt,acrossDual_diff nz,src⟩

end Ricci5.Kummer.RealGeometry
