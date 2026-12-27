import Ricci5.ParabolicFiniteSlab
import Ricci5.CapMaterialEnergyIdentity
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Multiplication

/-! Passing the terminal test identity to individual components preserves the
actual initial data, including off-diagonal couplings of the system. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {ι V H : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}

theorem adjoint_blockDiag (J : V →L[ℝ] H) :
    (blockDiag ι J).adjoint=blockDiag ι J.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,PiLp.inner_apply,PiLp.inner_apply]
  simp only [blockDiag_apply,ContinuousLinearMap.adjoint_inner_left]

theorem component_mass_evolution [TopologicalSpace.SeparableSpace V]
    (ht : 0<T) (J : V →L[ℝ] H)
    (A : ℝ → EnergyProduct ι V →L[ℝ] EnergyProduct ι V)
    (am : ∀ x, AEStronglyMeasurable (fun t => A t x) (timeMeasure T)) {C : ℝ}
    (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤C)
    (u f : timeL2 (EnergyProduct ι V) T) (u₀ : EnergyProduct ι H)
    (weak : ∀ φ : terminalTests (EnergyProduct ι V) T,
      (∫ t, ⟪u t,A t (φ.val t)⟫_ℝ ∂timeMeasure T) -
      (∫ t, ⟪blockDiag ι J (u t),blockDiag ι J (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
      (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,blockDiag ι J (φ.val 0)⟫_ℝ)
    (i : ι) :
    ∃ (v : timeL2 V T) (w : timeH1 V T),
      v =ᵐ[timeMeasure T] (fun t => u t i) ∧
      (fun t => J.adjoint (J (v t))) =ᵐ[timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] (fun t => f t i-((A t).adjoint (u t)) i) ∧
      w.initial=J.adjoint (u₀ i) := by
  obtain ⟨w,mass,dyn,init⟩ := weak_mass_evolution ht (blockDiag ι J) A am ab u f u₀ weak
  let P : EnergyProduct ι V →L[ℝ] V := PiLp.proj 2 (fun _ : ι => V) i
  obtain ⟨r,ri,rv,rd⟩ := exists_timeH1_comp_clm P w
  let v := P.compLpL 2 (timeMeasure T) u
  have ve : v =ᵐ[timeMeasure T] (fun t => u t i) := P.coeFn_compLpL _
  refine ⟨v,r,ve,?_,?_,?_⟩
  · have atT : ∀ᵐ t ∂timeMeasure T, t∈Icc (0:ℝ) T := ae_restrict_mem measurableSet_Icc
    filter_upwards [ve,mass,atT] with t hv hm ht
    rw [rv t ht,←hm,adjoint_blockDiag,hv]
    rfl
  · filter_upwards [rd,dyn] with t hr hd
    rw [hr,hd]
    rfl
  · rw [ri,init,adjoint_blockDiag]
    rfl
end Ricci5.Parabolic
