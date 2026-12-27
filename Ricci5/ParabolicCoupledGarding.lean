import Ricci5.ParabolicCoupledOperator

/-! Coercivity up to the square of the reference mass for the complete
matrix of fibre interactions. Only the principal part needs a lower bound. -/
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


theorem coupledOperator_garding (J : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V)
    {c b : ℝ} (hc : 0<c) (hb : 0≤b)
    (ell : ∀ᵐ t ∂timeMeasure T, ∀ x, c*‖x‖^2≤⟪A t x,x⟫_ℝ+b*‖J x‖^2)
    (Z : ι → ι → ℝ → V →L[ℝ] H) (hz : ∀ i j, ContinuousOn (Z i j) (Icc 0 T)) :
    ∃ D : ℝ, 0≤D ∧ ∀ᵐ t ∂timeMeasure T, ∀ x : EnergyProduct ι V,
      0≤⟪coupledOperator J A Z t x,x⟫_ℝ+D*‖blockDiag ι J x‖^2 := by
  let I := blockDiag ι J
  let R := fun t => blockTerms (fun i j => Z i j t)
  have zc : ContinuousOn R (Icc (0:ℝ) T) := blockTerms_continuousOn Z hz
  obtain ⟨K,kb⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn (f:=R) zc
  refine ⟨b+K^2/(2*c),by positivity,?_⟩
  filter_upwards [ell,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t hp ht
  intro x
  have bx (y : EnergyProduct ι V) : c*‖y‖^2≤⟪blockDiag ι (A t) y,y⟫_ℝ+b*‖I y‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.inner_apply,PiLp.norm_sq_eq_of_L2,Finset.mul_sum,
      Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hp (y i)
  have eqn := garding_of_lower_order I (A:=blockDiag ι (A t)) (L:=(R t).adjoint) hc
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using kb t ht : ‖(R t).adjoint‖≤K) bx x
  change 0≤⟪(blockDiag ι (A t)+I.adjoint.comp (R t)) x,x⟫_ℝ+(b+K^2/(2*c))*‖I x‖^2
  have h := (show 0≤c/2*‖x‖^2 by positivity).trans eqn
  simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,inner_add_left,
    ContinuousLinearMap.adjoint_inner_left,real_inner_comm (I x) (R t x)] using h

end Ricci5.Parabolic
