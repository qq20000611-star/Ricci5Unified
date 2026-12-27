import Ricci5.KummerRoughSite

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The real parametrization, tangent map, quadratic form and covector
evaluation are pulled back together by a fixed linear coordinate change. -/
noncomputable section
open Set Filter Topology Function Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Concentration Concentration.Physical
open EHMaximum.RealChart

theorem RoughSite.linear {P : BackgroundScale} {g : R → Mat} {u : OneForm → R → R}
    {x : R} (L : R ≃L[ℝ] R) (s : RoughSite P g u (L x)) {h : R → Mat}
    {w : OneForm → R → R} (pos : ∀ᶠ z in 𝓝 x, (h z).PosDef)
    (energy : ∀ z v : R, v ⬝ᵥ (h z *ᵥ v) = (L v) ⬝ᵥ (g (L z) *ᵥ (L v)))
    (form : ∀ f z v, w f z ⬝ᵥ v = u f (L z) ⬝ᵥ L v) :
    Nonempty (RoughSite P h w x) := by
  have lim : Tendsto L (𝓝 x) (𝓝 (L x)) := L.continuous.continuousAt
  refine ⟨⟨s.index, s.param ∘ L, ?_, ?_, ?_⟩⟩
  · filter_upwards [lim.eventually s.smooth] with z hz
    exact hz.comp z L.contDiff.contDiffAt
  · rw [L.comp_right_fderiv]
    exact s.bij.comp L.bijective
  · filter_upwards [pos,lim.eventually s.data] with z hz data
    obtain ⟨p,ep,rep,read⟩ := data
    refine ⟨p,ep,⟨hz,?_⟩,?_⟩
    · intro v
      have e := rep.energy (coord.symm (L (coord v)))
      rw [ContinuousLinearEquiv.apply_symm_apply] at e
      rw [energy,L.comp_right_fderiv,ContinuousLinearMap.comp_apply]
      exact e
    · intro f v
      have e := read f (coord.symm (L (coord v)))
      rw [ContinuousLinearEquiv.apply_symm_apply] at e
      rw [form,L.comp_right_fderiv,ContinuousLinearMap.comp_apply]
      exact e

end Ricci5.Kummer.RealGeometry
