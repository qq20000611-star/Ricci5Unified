import Ricci5.ParabolicGardingSlab

/-! A time dependent, possibly fibre-integral lower order feedback can
act on the differentiated test. The principal form and mass are kept
separate in the conclusion. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ}

theorem full_slab_order_one (ht : 0<T) (J : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V)
    (meas : ∀ v, AEStronglyMeasurable (fun t => A t v) (timeMeasure T))
    (C : ℝ≥0) (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤(C:ℝ))
    {c b : ℝ} (hc : 0<c) (hb : 0≤b)
    (principal : ∀ᵐ t ∂timeMeasure T, ∀ x, c*‖x‖^2≤⟪A t x,x⟫_ℝ+b*‖J x‖^2)
    (Z : ℝ → V →L[ℝ] H) (hz : ContinuousOn Z (Icc 0 T)) :
    ∃ K : ℝ, 0≤K ∧ (∀ t∈Icc 0 T, ‖Z t‖≤K) ∧
      ∀ (f : timeL2 V T) (u₀ : H), ∃ u : timeL2 V T,
      ‖u‖≤Real.exp ((b+K^2/(2*c))*T)*((‖f‖+‖u₀‖)*max (c/2)⁻¹ 2) ∧
      ∀ φ : terminalTests V T,
        (∫ t, ⟪u t,A t (φ.val t)⟫_ℝ+⟪J (u t),Z t (φ.val t)⟫_ℝ ∂timeMeasure T) -
          (∫ t, ⟪J (u t),J (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
          (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,J (φ.val 0)⟫_ℝ := by
  obtain ⟨K,zb⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have kn : 0≤K := (norm_nonneg (Z 0)).trans (zb 0 ⟨le_rfl,ht.le⟩)
  let B (t : ℝ) := A t+J.adjoint.comp (Z t)
  have bm v : AEStronglyMeasurable (fun t => B t v) (timeMeasure T) := by
    apply (meas v).add
    exact (J.adjoint.continuous.comp_continuousOn (hz.clm_apply continuousOn_const)).aestronglyMeasurable measurableSet_Icc
  let D : ℝ≥0 := C+‖J.adjoint‖₊*⟨K,kn⟩
  have bb : ∀ᵐ t ∂timeMeasure T, ‖B t‖≤(D:ℝ) := by
    filter_upwards [ab,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t atb ht
    exact (norm_add_le _ _).trans (add_le_add atb ((J.adjoint.opNorm_comp_le (Z t)).trans
      (mul_le_mul_of_nonneg_left (zb t ht) (norm_nonneg _))))
  let l := b+K^2/(2*c)
  have ln : 0≤l := add_nonneg hb (by positivity)
  have bc : ∀ᵐ t ∂timeMeasure T, ∀ x, (c/2)*‖x‖^2≤⟪B t x,x⟫_ℝ+l*‖J x‖^2 := by
    filter_upwards [principal,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t hp ht
    intro x
    have eqn := garding_of_lower_order J (A:=A t) (L:=(Z t).adjoint) hc
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using zb t ht : ‖(Z t).adjoint‖≤K) hp x
    simpa only [B,l,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,inner_add_left,
      ContinuousLinearMap.adjoint_inner_left,real_inner_comm (J x) (Z t x)] using eqn
  refine ⟨K,kn,zb,fun f u₀ => ?_⟩
  obtain ⟨u,nu,w⟩ := full_slab_garding_solution ht J B bm D bb (half_pos hc) ln bc f u₀
  refine ⟨u,nu,fun φ => ?_⟩
  have eqn := w φ
  have integrand (t : ℝ) : ⟪u t,B t (φ.val t)⟫_ℝ=⟪u t,A t (φ.val t)⟫_ℝ+⟪J (u t),Z t (φ.val t)⟫_ℝ := by
    simp only [B,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,inner_add_right,J.adjoint_inner_right]
  simpa only [integrand] using eqn

end Ricci5.Parabolic
