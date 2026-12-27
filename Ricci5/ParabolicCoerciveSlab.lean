import Ricci5.ParabolicTerminalTests
import DifferentialGeometry.Analysis.Integration.Lp.Operator
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A full finite-time variational inverse for a measurable bounded coercive
operator family, including general spatially nonlocal coefficients. The
forcing lies in the energy dual (identified by Riesz), the initial datum in
the mass Hilbert space. The time interval is prescribed in advance. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}

theorem integrated_coercive (A : ℝ → V →L[ℝ] V)
    (meas : ∀ v, AEStronglyMeasurable (fun t => A t v) (timeMeasure T))
    (C : ℝ≥0) (bound : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤(C:ℝ))
    {c : ℝ} (point : ∀ᵐ t ∂timeMeasure T, ∀ x, c*‖x‖^2≤⟪A t x,x⟫_ℝ) (w : timeL2 V T) :
    c*‖w‖^2≤⟪Lp.multiplicationOperator A meas C bound w,w⟫_ℝ := by
  rw [←real_inner_self_eq_norm_sq w,L2.inner_def,L2.inner_def,←integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (𝕜:=ℝ) w w).const_mul c)
    (L2.integrable_inner (𝕜:=ℝ) _ w)
  filter_upwards [point,Lp.multiplicationOperator_apply_ae A meas C bound w] with t h k
  rw [k,real_inner_self_eq_norm_sq]
  exact h _

theorem mass_terminal_boundary (J : V →L[ℝ] H) (ht : 0<T) (v : terminalTests V T) :
    2*⟪(J.adjoint.comp J).compLpL 2 (timeMeasure T) (terminalDerivative v),terminalValue v⟫_ℝ =
      -‖terminalTrace J v‖^2 := by
  rw [L2.inner_def]
  have eq := integral_congr_ae (μ:=timeMeasure T) (f:=fun t =>
    ⟪((J.adjoint.comp J).compLpL 2 (timeMeasure T) (terminalDerivative v)) t,(terminalValue v) t⟫_ℝ)
    (g:=fun t => ⟪J (deriv v.val t),J (v.val t)⟫_ℝ) (by
      filter_upwards [(J.adjoint.comp J).coeFn_compLpL (terminalDerivative v),
        (terminal_deriv_mem v).coeFn_toLp,(terminal_mem v).coeFn_toLp] with t h d u
      change (terminalDerivative v) t=deriv v.val t at d
      change (terminalValue v) t=v.val t at u
      rw [h,u,d,ContinuousLinearMap.comp_apply,J.adjoint_inner_left])
  rw [eq]
  exact terminal_energy_identity ht J v

theorem full_slab_variational_solution (ht : 0<T) (J : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V)
    (meas : ∀ v, AEStronglyMeasurable (fun t => A t v) (timeMeasure T))
    (C : ℝ≥0) (bound : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤(C:ℝ)) {c : ℝ} (hc : 0<c)
    (coercive : ∀ᵐ t ∂timeMeasure T, ∀ x, c*‖x‖^2≤⟪A t x,x⟫_ℝ)
    (f : timeL2 V T) (u₀ : H) :
    ∃ u : timeL2 V T, ‖u‖≤(‖f‖+‖u₀‖)*max c⁻¹ 2 ∧
      ∀ φ : terminalTests V T,
        (∫ t, ⟪u t,A t (φ.val t)⟫_ℝ ∂timeMeasure T) -
          (∫ t, ⟪J (u t),J (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
          (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,J (φ.val 0)⟫_ℝ := by
  let op := Lp.multiplicationOperator (p:=2) A meas C bound
  let mass := (J.adjoint.comp J).compLpL 2 (timeMeasure T)
  let B : terminalTests V T →ₗ[ℝ] timeL2 V T :=
    (op.toLinearMap.comp terminalValue)-(mass.toLinearMap.comp terminalDerivative)
  let K := max c⁻¹ 2
  have k2 : 2≤K := le_max_right _ _
  have kn : 0≤K := by linarith
  have kc : 1≤K*c := by
    calc
      1 = c⁻¹*c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le
  have energy (φ : terminalTests V T) :
      ‖terminalValue φ‖^2+‖terminalTrace J φ‖^2≤K*⟪B φ,terminalValue φ⟫_ℝ := by
    have cp := integrated_coercive A meas C bound coercive (terminalValue φ)
    have tr := mass_terminal_boundary J ht φ
    change 2*⟪mass (terminalDerivative φ),terminalValue φ⟫_ℝ = -_ at tr
    change _≤K*⟪op (terminalValue φ)-mass (terminalDerivative φ),terminalValue φ⟫_ℝ
    rw [inner_sub_left]
    apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_right cp _) kn)
    nlinarith only [tr,mul_nonneg (sub_nonneg.mpr kc) (sq_nonneg ‖terminalValue φ‖),
      mul_nonneg (sub_nonneg.mpr k2) (sq_nonneg ‖terminalTrace J φ‖),
      congrArg (K * ·) tr]
  obtain ⟨u,norm,weak⟩ := solve_from_adjoint_energy B terminalValue (terminalTrace J) kn energy f u₀
  refine ⟨u,norm,fun φ => ?_⟩
  have w := weak φ
  change ⟪u,op (terminalValue φ)-mass (terminalDerivative φ)⟫_ℝ=⟪f,terminalValue φ⟫_ℝ+_ at w
  rw [inner_sub_right,L2.inner_def,L2.inner_def,L2.inner_def] at w
  have cv := (terminal_mem φ).coeFn_toLp
  have cd := (terminal_deriv_mem φ).coeFn_toLp
  change terminalValue φ =ᵐ[timeMeasure T] φ.val at cv
  change terminalDerivative φ =ᵐ[timeMeasure T] deriv φ.val at cd
  have ca : (fun t => ⟪u t,(op (terminalValue φ)) t⟫_ℝ) =ᵐ[timeMeasure T] fun t => ⟪u t,A t (φ.val t)⟫_ℝ := by
    filter_upwards [Lp.multiplicationOperator_apply_ae A meas C bound (terminalValue φ),cv] with t a h
    change (op (terminalValue φ)) t=A t ((terminalValue φ) t) at a
    rw [a,h]
  have cm : (fun t => ⟪u t,(mass (terminalDerivative φ)) t⟫_ℝ) =ᵐ[timeMeasure T]
      fun t => ⟪J (u t),J (deriv φ.val t)⟫_ℝ := by
    filter_upwards [(J.adjoint.comp J).coeFn_compLpL (terminalDerivative φ),cd] with t a h
    change (mass (terminalDerivative φ)) t=J.adjoint (J ((terminalDerivative φ) t)) at a
    rw [a,h,J.adjoint_inner_right]
  have cf : (fun t => ⟪f t,(terminalValue φ) t⟫_ℝ) =ᵐ[timeMeasure T] fun t => ⟪f t,φ.val t⟫_ℝ := by
    filter_upwards [cv] with t h
    rw [h]
  rwa [integral_congr_ae ca,integral_congr_ae cm,integral_congr_ae cf] at w

end Ricci5.Parabolic
