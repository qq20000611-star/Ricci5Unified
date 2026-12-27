import Ricci5.CapComponentEnergy

/-! The operator of the full finite system, including the derivative acting
on the test field. This identifies the abstract coefficient in the energy
balance without extra hypotheses on its adjoint. -/
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1400000
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable {ι V H : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace V] [CompleteSpace H] {T : ℝ}

def coupledOperator (J : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V) (Z : ι → ι → ℝ → V →L[ℝ] H)
    (t : ℝ) : EnergyProduct ι V →L[ℝ] EnergyProduct ι V :=
  blockDiag ι (A t)+(blockDiag ι J).adjoint.comp (blockTerms (fun i j => Z i j t))

theorem coupledOperator_form (J : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V)
    (Z : ι → ι → ℝ → V →L[ℝ] H) (t : ℝ) (x y : EnergyProduct ι V) :
    ⟪x,coupledOperator J A Z t y⟫_ℝ =
      (∑ i, ⟪x i,A t (y i)⟫_ℝ) + (∑ i, ⟪J (x i),∑ j, Z i j t (y j)⟫_ℝ) := by
  simp only [coupledOperator,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    inner_add_right,ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply,blockDiag_apply,blockTerms_apply]

theorem coupledOperator_bounds (J : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V)
    (meas : ∀ v, AEStronglyMeasurable (fun t => A t v) (timeMeasure T)) {C : ℝ}
    (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤C)
    (Z : ι → ι → ℝ → V →L[ℝ] H) (hz : ∀ i j, ContinuousOn (Z i j) (Icc 0 T)) :
    (∀ x, AEStronglyMeasurable (fun t => coupledOperator J A Z t x) (timeMeasure T)) ∧
      ∃ D : ℝ, ∀ᵐ t ∂timeMeasure T, ‖coupledOperator J A Z t‖≤D := by
  have am (x : EnergyProduct ι V) : AEStronglyMeasurable (fun t => blockDiag ι (A t) x) (timeMeasure T) := by
    classical
    let S (i : ι) := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => V)).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.single ℝ (fun _ : ι => V) i)
    have tot (t : ℝ) : blockDiag ι (A t) x=∑ i, S i (A t (x i)) := by
      ext k
      simp [S,WithLp.ofLp_sum,Finset.sum_apply,Pi.single_apply]
    simp_rw [tot]
    have fn : (fun t => ∑ i, S i (A t (x i)))=(∑ i, fun t => S i (A t (x i))) := by
      funext t
      rw [Finset.sum_apply]
    rw [fn]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      (S i).continuous.comp_aestronglyMeasurable (meas (x i))
  let I := blockDiag ι J
  have zc := blockTerms_continuousOn Z hz
  obtain ⟨K,kb⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn (f:=fun t => blockTerms (fun i j => Z i j t)) zc
  constructor
  · intro x
    apply (am x).add
    exact (I.adjoint.continuous.comp_continuousOn (zc.clm_apply continuousOn_const)).aestronglyMeasurable measurableSet_Icc
  · refine ⟨C+‖I.adjoint‖*K,?_⟩
    filter_upwards [ab,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t atb ht
    exact (norm_add_le _ _).trans (add_le_add ((blockDiag_norm (ι:=ι) (A t)).trans atb)
      ((I.adjoint.opNorm_comp_le (blockTerms (fun i j => Z i j t))).trans
        (mul_le_mul_of_nonneg_left (kb t ht) (norm_nonneg _))))

end Ricci5.Parabolic
