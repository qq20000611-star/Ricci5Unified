import Ricci5.ParabolicCoerciveSlab
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A bounded lower-order term can have either sign. Exponential reweighting
removes the mass shift in the weak equation, including its initial term. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}

private abbrev expWeight (l t : ℝ) := Real.exp (l*t)

private theorem weight_bound {l t T : ℝ} (h : t∈Icc (0:ℝ) T) :
    expWeight l t≤Real.exp (max l 0*T) := by
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_max_left l 0) h.1).trans
    (mul_le_mul_of_nonneg_left h.2 (le_max_right l 0))

private theorem weighted_mem (l : ℝ) (u : timeL2 V T) :
    MemLp (fun t => expWeight l t • u t) 2 (timeMeasure T) := by
  apply (Lp.memLp u).of_le_mul (c:=Real.exp (max l 0*T))
  · apply AEStronglyMeasurable.smul _ (Lp.aestronglyMeasurable u)
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t ht
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (weight_bound ht) (norm_nonneg _)

private def reweight (l : ℝ) (u : timeL2 V T) : timeL2 V T := (weighted_mem l u).toLp _

private theorem reweight_norm (l : ℝ) (u : timeL2 V T) :
    ‖reweight l u‖≤Real.exp (max l 0*T)*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(weighted_mem l u).coeFn_toLp,
    ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t eqn ht
  change reweight l u t=expWeight l t • u t at eqn
  rw [eqn,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (weight_bound ht) (norm_nonneg _)

private def weightedTest (l : ℝ) (φ : terminalTests V T) : terminalTests V T :=
  ⟨fun t => expWeight l t • φ.val t,
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul φ.property.1,
    by simp only [φ.property.2,smul_zero]⟩

private theorem weightedTest_deriv (l : ℝ) (φ : terminalTests V T) (t : ℝ) :
    deriv (weightedTest l φ).val t=
      expWeight l t • deriv φ.val t+(expWeight l t*l) • φ.val t := by
  have w : HasDerivAt (expWeight l) (expWeight l t*l) t := by
    change HasDerivAt (fun s : ℝ => Real.exp (l*s)) (Real.exp (l*t)*l) t
    simpa using ((hasDerivAt_id t).const_mul l).exp
  exact (w.smul (φ.property.1.differentiable (by norm_num) t).hasDerivAt).deriv

private theorem operator_test_integrable (u : timeL2 V T) (A : ℝ → V →L[ℝ] V)
    (meas : ∀ v, AEStronglyMeasurable (fun t => A t v) (timeMeasure T))
    (C : ℝ≥0) (bound : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤(C:ℝ)) (φ : terminalTests V T) :
    Integrable (fun t => ⟪u t,A t (φ.val t)⟫_ℝ) (timeMeasure T) := by
  let b := Lp.multiplicationOperator A meas C bound (terminalValue φ)
  apply (L2.integrable_inner (𝕜:=ℝ) u b).congr
  filter_upwards [Lp.multiplicationOperator_apply_ae A meas C bound (terminalValue φ),
    (terminal_mem φ).coeFn_toLp] with t B h
  change b t=A t (terminalValue φ t) at B
  change terminalValue φ t=φ.val t at h
  rw [B,h]

private theorem deriv_test_integrable (u : timeL2 V T) (J : V →L[ℝ] H) (φ : terminalTests V T) :
    Integrable (fun t => ⟪J (u t),J (deriv φ.val t)⟫_ℝ) (timeMeasure T) := by
  let a := J.compLpL 2 (timeMeasure T) u
  let b := J.compLpL 2 (timeMeasure T) (terminalDerivative φ)
  apply (L2.integrable_inner (𝕜:=ℝ) a b).congr
  filter_upwards [J.coeFn_compLpL u,J.coeFn_compLpL (terminalDerivative φ),
    (terminal_deriv_mem φ).coeFn_toLp] with t A B h
  change a t=J (u t) at A
  change b t=J (terminalDerivative φ t) at B
  change terminalDerivative φ t=deriv φ.val t at h
  rw [A,B,h]

theorem full_slab_garding_solution (ht : 0<T) (J : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V)
    (meas : ∀ v, AEStronglyMeasurable (fun t => A t v) (timeMeasure T))
    (C : ℝ≥0) (bound : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤(C:ℝ)) {c l : ℝ} (hc : 0<c) (hl : 0≤l)
    (garding : ∀ᵐ t ∂timeMeasure T, ∀ x, c*‖x‖^2≤⟪A t x,x⟫_ℝ+l*‖J x‖^2)
    (f : timeL2 V T) (u₀ : H) :
    ∃ u : timeL2 V T, ‖u‖≤Real.exp (l*T)*((‖f‖+‖u₀‖)*max c⁻¹ 2) ∧
      ∀ φ : terminalTests V T,
        (∫ t, ⟪u t,A t (φ.val t)⟫_ℝ ∂timeMeasure T) -
          (∫ t, ⟪J (u t),J (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
          (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,J (φ.val 0)⟫_ℝ := by
  let S := l • (J.adjoint.comp J)
  let B (t : ℝ) := A t+S
  have bm v : AEStronglyMeasurable (fun t => B t v) (timeMeasure T) :=
    (meas v).add aestronglyMeasurable_const
  have bb : ∀ᵐ t ∂timeMeasure T, ‖B t‖≤((C+‖S‖₊:ℝ≥0):ℝ) := by
    filter_upwards [bound] with t h
    exact (norm_add_le _ _).trans (add_le_add h le_rfl)
  have bc : ∀ᵐ t ∂timeMeasure T, ∀ x, c*‖x‖^2≤⟪B t x,x⟫_ℝ := by
    filter_upwards [garding] with t h
    intro x
    simpa [B,S,inner_add_left,real_inner_smul_left,J.adjoint_inner_left,real_inner_self_eq_norm_sq] using h x
  obtain ⟨v,vn,weak⟩ := full_slab_variational_solution ht J B bm (C+‖S‖₊) bb hc bc (reweight (-l) f) u₀
  let u := reweight l v
  have nf : ‖reweight (-l) f‖≤‖f‖ := by
    simpa [max_eq_right (neg_nonpos.mpr hl)] using reweight_norm (-l) f
  have nv : ‖v‖≤(‖f‖+‖u₀‖)*max c⁻¹ 2 :=
    vn.trans (mul_le_mul_of_nonneg_right (add_le_add nf le_rfl) (by positivity))
  have nu : ‖u‖≤Real.exp (l*T)*((‖f‖+‖u₀‖)*max c⁻¹ 2) := by
    exact (by simpa [max_eq_left hl] using reweight_norm l v : ‖u‖≤Real.exp (l*T)*‖v‖).trans
      (mul_le_mul_of_nonneg_left nv (Real.exp_pos _).le)
  refine ⟨u,nu,fun φ => ?_⟩
  let ψ := weightedTest l φ
  have eqn := weak ψ
  rw [←integral_sub (operator_test_integrable v B bm _ bb ψ) (deriv_test_integrable v J ψ)] at eqn
  rw [←integral_sub (operator_test_integrable u A meas _ bound φ) (deriv_test_integrable u J φ)]
  have lhs : (fun t => ⟪v t,B t (ψ.val t)⟫_ℝ-⟪J (v t),J (deriv ψ.val t)⟫_ℝ) =ᵐ[timeMeasure T]
      (fun t => ⟪u t,A t (φ.val t)⟫_ℝ-⟪J (u t),J (deriv φ.val t)⟫_ℝ) := by
    filter_upwards [(weighted_mem l v).coeFn_toLp] with t h
    change u t=expWeight l t • v t at h
    rw [show deriv ψ.val t=_ from weightedTest_deriv l φ t,h]
    change ⟪v t,(A t+l • J.adjoint.comp J) (expWeight l t • φ.val t)⟫_ℝ-_ = _
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      map_add,map_smul,inner_add_right,real_inner_smul_left,real_inner_smul_right,J.adjoint_inner_right,RingHom.id_apply]
    ring
  have force : (fun t => ⟪(reweight (-l) f) t,ψ.val t⟫_ℝ) =ᵐ[timeMeasure T] fun t => ⟪f t,φ.val t⟫_ℝ := by
    filter_upwards [(weighted_mem (-l) f).coeFn_toLp] with t h
    change (reweight (-l) f) t=expWeight (-l) t • f t at h
    change ⟪(reweight (-l) f) t,expWeight l t • φ.val t⟫_ℝ=_
    rw [h,real_inner_smul_left,real_inner_smul_right,←mul_assoc,←Real.exp_add]
    simp [neg_mul]
  have tr : ψ.val 0=φ.val 0 := by change Real.exp (l*0) • _=_; simp
  rwa [integral_congr_ae lhs,integral_congr_ae force,tr] at eqn

theorem garding_of_lower_order (J : V →L[ℝ] H) {A : V →L[ℝ] V} {L : H →L[ℝ] V}
    {c b K : ℝ} (hc : 0<c) (hK : ‖L‖≤K)
    (principal : ∀ x, c*‖x‖^2≤⟪A x,x⟫_ℝ+b*‖J x‖^2) (x : V) :
    (c/2)*‖x‖^2≤⟪(A+(L.comp J)) x,x⟫_ℝ+(b+K^2/(2*c))*‖J x‖^2 := by
  have cross : - (K*‖J x‖*‖x‖) ≤ ⟪L (J x),x⟫_ℝ := by
    have h := (abs_real_inner_le_norm (L (J x)) x).trans
      (mul_le_mul_of_nonneg_right ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) (norm_nonneg _))
    exact (abs_le.mp h).1
  change _≤⟪A x+L (J x),x⟫_ℝ+_
  rw [inner_add_left]
  have d : 0 < 2*c := by positivity
  have young : K*‖J x‖*‖x‖ ≤ (c/2)*‖x‖^2+K^2/(2*c)*‖J x‖^2 := by
    field_simp [hc.ne']
    nlinarith only [sq_nonneg (c*‖x‖-K*‖J x‖)]
  nlinarith only [principal x,cross,young]

end Ricci5.Parabolic
