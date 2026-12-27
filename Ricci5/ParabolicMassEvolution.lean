import Ricci5.ParabolicMassTrace
import Ricci5.ParabolicCoerciveSlab

/-! Weak terminal tests yield the initial mass and its time derivative.
The adjoint of the spatial operator is needed because the integrated form
applies the original operator to the test. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}

theorem weak_mass_evolution (ht : 0<T) (J : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V)
    (am : ∀ x, AEStronglyMeasurable (fun t => A t x) (timeMeasure T)) {C : ℝ}
    (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤C) (u f : timeL2 V T) (u₀ : H)
    (weak : ∀ φ : terminalTests V T,
      (∫ t, ⟪u t,A t (φ.val t)⟫_ℝ ∂timeMeasure T) -
        (∫ t, ⟪J (u t),J (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
        (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,J (φ.val 0)⟫_ℝ) :
    ∃ w : timeH1 V T, (fun t => J.adjoint (J (u t))) =ᵐ[timeMeasure T] w.toFun ∧
      w.deriv =ᵐ[timeMeasure T] (fun t => f t-(A t).adjoint (u t)) ∧ w.initial=J.adjoint u₀ := by
  let R := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap
  let S := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let E (t : ℝ) := (A t).adjoint (u t)
  have em : AEStronglyMeasurable E (timeMeasure T) := by
    let F (t : ℝ) := (R (u t)).comp (A t)
    have ea : ∀ t, E t=(InnerProductSpace.toDual ℝ V).symm (F t) := by
      intro t
      apply (InnerProductSpace.toDual ℝ V).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      ext x
      exact (A t).adjoint_inner_left _ _
    simp_rw [show E=(fun t => (InnerProductSpace.toDual ℝ V).symm (F t)) from funext ea]
    apply dualRepresentative_aestronglyMeasurable_of_apply_aestronglyMeasurable
    intro x
    exact (Lp.aestronglyMeasurable u).inner (am x)
  have eL : MemLp E 2 (timeMeasure T) := by
    refine (Lp.memLp u).of_le_mul em (c:=C) ?_
    filter_upwards [ab] with t atb
    exact ((A t).adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using atb) (norm_nonneg _))
  let p (t : ℝ) := R (J.adjoint (J (u t)))
  let q (t : ℝ) := R (f t-E t)
  let p₀ := R (J.adjoint u₀)
  have hp : MemLp p 2 (timeMeasure T) := (R.comp (J.adjoint.comp J)).comp_memLp u
  have hq : MemLp q 2 (timeMeasure T) := R.comp_memLp' ((Lp.memLp f).sub eL)
  have integ (v : terminalTests V T) (U : timeL2 V T) :
      Integrable (fun t => ⟪U t,v.val t⟫_ℝ) (timeMeasure T) := by
    have eq := (terminal_mem v).coeFn_toLp
    exact (L2.integrable_inner (𝕜:=ℝ) U (terminalValue v)).congr (eq.mono fun t he => congrArg (inner ℝ (U t)) he)
  have eqw (v : terminalTests V T) :
      (∫ t, p t (deriv v.val t) ∂timeMeasure T)+(∫ t, q t (v.val t) ∂timeMeasure T) = -p₀ (v.val 0) := by
    have ea : Integrable (fun t => ⟪E t,v.val t⟫_ℝ) (timeMeasure T) :=
      (integ v (eL.toLp E)).congr (eL.coeFn_toLp.mono fun t he => congrArg (fun y => inner ℝ y (v.val t)) he)
    have first (t : ℝ) : p t (deriv v.val t)=⟪J (u t),J (deriv v.val t)⟫_ℝ := J.adjoint_inner_left _ _
    have second (t : ℝ) : q t (v.val t)=⟪f t,v.val t⟫_ℝ-⟪E t,v.val t⟫_ℝ := inner_sub_left _ _ _
    have third (t : ℝ) : ⟪E t,v.val t⟫_ℝ=⟪u t,A t (v.val t)⟫_ℝ := (A t).adjoint_inner_left _ _
    have initial : p₀ (v.val 0)=⟪u₀,J (v.val 0)⟫_ℝ := J.adjoint_inner_left _ _
    simp_rw [first,second]
    rw [integral_sub (integ v f) ea,initial]
    simp_rw [third]
    linarith only [weak v]
  obtain ⟨w,pw,dw,wi⟩ := mass_trace_of_terminal_tests ht p q p₀ hp hq eqw
  obtain ⟨z,zi,zw,zd⟩ := exists_timeH1_comp_clm S w
  refine ⟨z,?_,?_,?_⟩
  · filter_upwards [pw,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t a b
    rw [zw t b,←a]
    exact ((InnerProductSpace.toDual ℝ V).symm_apply_apply _).symm
  · filter_upwards [zd,dw] with t a b
    rw [a,b]
    exact (InnerProductSpace.toDual ℝ V).symm_apply_apply _
  · rw [zi,wi]
    exact (InnerProductSpace.toDual ℝ V).symm_apply_apply _

end Ricci5.Parabolic
