import Ricci5.KummerPolarOnto

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Change of variables on the affine cap in the four real coordinates used by the reference Haar measure. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms RealCoordinates Forms
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


open MeasureTheory

def polarMap (a : ℝ) : Space4 → Space4 := components ∘ eulerPoint a

theorem polar_deriv {a : ℝ} (ha : 0 < a) {x : Space4} (hx : x ∈ EguchiHanson.chart a) :
    DifferentiableAt ℝ (polarMap a) x ∧
    |(fderiv ℝ (polarMap a) x).det| = (x 0)^3 * Real.sin (x 1) / 2 := by
  let E := components.toContinuousLinearEquiv
  have de := (euler_smooth ha hx).differentiableAt (by simp)
  have d : HasFDerivAt (polarMap a) (E.toContinuousLinearMap.comp (fderiv ℝ (eulerPoint a) x)) x :=
    E.hasFDerivAt.comp x de.hasFDerivAt
  refine ⟨d.differentiableAt,?_⟩
  let b := Pi.basisFun ℝ (Fin 4)
  have eq : LinearMap.toMatrix b b (fderiv ℝ (polarMap a) x).toLinearMap =
      tangentBasis.toMatrix (eulerAxes a x) := by
    ext i j
    rw [LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply,d.fderiv]
    simp only [b,Pi.basisFun_repr,Pi.basisFun_apply,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply,euler_fderiv ha hx,tangentBasis,Module.Basis.map_repr,
      LinearEquiv.trans_apply]
    rfl
  change |LinearMap.det (fderiv ℝ (polarMap a) x).toLinearMap| = _
  rw [← LinearMap.det_toMatrix b,eq,← Module.Basis.det_apply,euler_det ha hx,abs_neg,
    abs_of_pos]
  have hp := ha.trans hx.1
  have ht := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  positivity

def polarDensity (a : ℝ) (g : C2 → ℝ) (x : Space4) :=
  ((x 0)^3 * Real.sin (x 1) / 2) * g (eulerPoint a x)

theorem polar_change {a S : ℝ} (ha : 0 < a) (hs : 0 < S) (g : C2 → ℝ)
    (hi : IntegrableOn (g ∘ components.symm) (components.symm ⁻¹' affineCell S)) :
    IntegrableOn (polarDensity a g) (polarCell a S) ∧
    (∫ y in components.symm ⁻¹' affineCell S, g (components.symm y)) =
      ∫ x in polarCell a S, polarDensity a g x := by
  have h : polarMap a '' polarCell a S = components.symm ⁻¹' affineCell S := by
    rw [polarMap,Set.image_comp,polar_image ha hs]
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa using hz
    · intro hx
      exact ⟨_,hx,components.apply_symm_apply x⟩
  have inj : InjOn (polarMap a) (polarCell a S) :=
    fun _ hx _ hy e => polar_inj ha S hx hy (components.injective e)
  have der : ∀ x ∈ polarCell a S, HasFDerivWithinAt (polarMap a)
      (fderiv ℝ (polarMap a) x) (polarCell a S) x :=
    fun _ hx => (polar_deriv ha (polar_chart hx)).1.hasFDerivAt.hasFDerivWithinAt
  have e : EqOn (fun x => |(fderiv ℝ (polarMap a) x).det| • (g ∘ components.symm) (polarMap a x))
      (polarDensity a g) (polarCell a S) := by
    intro x hx
    dsimp only
    rw [(polar_deriv ha (polar_chart hx)).2]
    simp only [polarDensity,polarMap,
      Function.comp_apply,LinearEquiv.symm_apply_apply,smul_eq_mul]
  have m := polarCell_meas a S
  rw [← h] at hi ⊢
  have ip := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m der inj _).mp hi
  refine ⟨ip.congr_fun e m,?_⟩
  exact (integral_image_eq_integral_abs_det_fderiv_smul volume m der inj
    (g ∘ components.symm)).trans (setIntegral_congr_fun m e)


end Ricci5.Kummer.EHBolt
