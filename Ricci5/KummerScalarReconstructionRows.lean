import Ricci5.KummerSmoothScalarReconstruction
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Both Hodge rows for the genuine smooth global reconstruction, evaluated
on a surface chart. Local smooth potentials always admit globally smooth
coordinate extensions agreeing on an open neighborhood of the point. -/
noncomputable section
open Metric Set Filter Function Topology
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric FibreWeight Concentration Wirtinger ChartCompactness

theorem scalar_extension {f : Resolved → ℂ} (hf : ScalarSmooth f) (i : ChartIndex) (p : i.domain) :
    ∃ v : Scalar, chartValue i f =ᶠ[𝓝 p.val] v.val := by
  obtain ⟨r,hr,ballSub⟩ := Metric.mem_nhds_iff.mp (i.domain_open.mem_nhds p.property)
  let b : ContDiffBump p.val := ⟨r/4,r/2,by linarith,by linarith⟩
  let t (x : C2) := b x • chartValue i f x
  have ht : ContDiff ℝ (⊤ : ℕ∞) t := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases inside : x∈i.domain
    · exact b.contDiffAt.smul ((hf i).contDiffAt (i.domain_open.mem_nhds inside))
    have far : b.rOut<dist x p.val := by
      have hn : ¬dist x p.val<r := fun he => inside (ballSub he)
      change r/2<_
      linarith
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(continuous_const (y:=b.rOut)).continuousAt.eventually_lt
      (continuous_id.dist continuous_const).continuousAt far] with y hy
    change b.rOut<dist y p.val at hy
    change b y • chartValue i f y=0
    rw [b.zero_of_le_dist hy.le,zero_smul]
  refine ⟨pack t ht,?_⟩
  filter_upwards [b.eventuallyEq_one] with y hy
  change chartValue i f y=b y • chartValue i f y
  rw [show b y=1 from hy,one_smul]

theorem grad_coeff (v : Scalar) (x : C2) :
    holPart (fderiv ℝ v.val x)=ChartCompactness.coordinates (holGradient v) x := by
  apply Prod.ext <;>
    simp only [holPart,ChartCompactness.coordinates,holGradient,Z,W,sign,Bool.false_eq_true,if_false,dir_apply,
      add_apply,mul_apply,C_apply] <;> ring

private def reconstructedCoeffs (P : BackgroundScale) (i : ChartIndex) (f g : Scalar) : Vec :=
  holGradient f + multiplyVec (C i.areaCoefficient) (partner (chartInverse P i) (holGradient g))

private theorem partner_value (P : BackgroundScale) (i : ChartIndex) (x : C2) (v : Vec) :
    ChartCompactness.coordinates (multiplyVec (C i.areaCoefficient) (partner (chartInverse P i) v)) x=
      partnerCoords P i x (ChartCompactness.coordinates v x) := by
  let H := chartInverse P i
  have e (j : Fin 2) : (raise H v j).val x=(H 0 j).val x*(v 0).val x+(H 1 j).val x*(v 1).val x := by
    simp only [raise,Fin.sum_univ_two,add_apply,mul_apply]
  apply Prod.ext
  · change i.areaCoefficient*(-star ((raise H v 1).val x))=
      -i.areaCoefficient*star ((H 0 1).val x*(v 0).val x+(H 1 1).val x*(v 1).val x)
    rw [e]; ring
  · change i.areaCoefficient*star ((raise H v 0).val x)=
      i.areaCoefficient*star ((H 0 0).val x*(v 0).val x+(H 1 0).val x*(v 1).val x)
    rw [e]

theorem reconstruction_germ (P : BackgroundScale) {f g : Resolved → ℂ}
    (hf : ScalarSmooth f) (hg : ScalarSmooth g) (i : ChartIndex) (p : i.domain) (h : i.param p∈i.active P.S)
    {v w : Scalar} (hv : chartValue i f =ᶠ[𝓝 p.val] v.val) (hw : chartValue i g =ᶠ[𝓝 p.val] w.val) :
    representative (reconstruction P hf hg).val i =ᶠ[𝓝 p.val] ChartCompactness.coordinates (reconstructedCoeffs P i v w) := by
  letI : Nonempty i.domain := ⟨p⟩
  have ht : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
  have hy : i.chart.symm p.val∈i.active P.S := by rw [i.chart_symm_param]; exact h
  have near := (i.chart.symm.continuousAt ht).preimage_mem_nhds ((i.active_open P.S).mem_nhds hy)
  filter_upwards [i.domain_open.mem_nhds p.property,near,eventually_eventually_nhds.mpr hv,
    eventually_eventually_nhds.mpr hw] with x hx hy h₁ h₂
  let q : i.domain := ⟨x,hx⟩
  change i.chart.symm q.val∈i.active P.S at hy
  rw [i.chart_symm_param q] at hy
  rw [representative_at _ i q,reconstruction_coefficients P hf hg (i.atParam q) hy]
  change holPart (fderiv ℝ (chartValue i f) x)+partnerCoords P i x (holPart (fderiv ℝ (chartValue i g) x))=_
  change chartValue i f =ᶠ[𝓝 x] v.val at h₁
  change chartValue i g =ᶠ[𝓝 x] w.val at h₂
  rw [h₁.fderiv_eq,h₂.fderiv_eq,grad_coeff,grad_coeff,←partner_value]
  rfl

/-- Both scalar divergences compute precisely the original curl and gauge
rows of a smooth one-form on the compact K3. -/
theorem physical_reconstruction_rows (P : BackgroundScale) {f g : Resolved → ℂ}
    (hf : ScalarSmooth f) (hg : ScalarSmooth g) (i : ChartIndex) (p : i.domain) (h : i.param p∈i.active P.S) :
    ∃ v w : Scalar, (chartValue i f =ᶠ[𝓝 p.val] v.val) ∧ (chartValue i g =ᶠ[𝓝 p.val] w.val) ∧
      let H := chartInverse P i
      let D := chartDensity P i
      let rows := hodgeRows (fun j l => (H j l).val p.val) (fderiv ℝ (representative (reconstruction P hf hg).val i) p.val)
      rows.1=i.areaCoefficient*star ((barDiv (raise H (holGradient w))).val p.val) ∧
        D.val p.val*rows.2=(barDiv (multiplyVec D (raise H (holGradient v)))).val p.val := by
  obtain ⟨v,hv⟩ := scalar_extension hf i p
  obtain ⟨w,hw⟩ := scalar_extension hg i p
  refine ⟨v,w,hv,hw,?_⟩
  dsimp only
  rw [(reconstruction_germ P hf hg i p h hv hw).fderiv_eq,hodgeRows_smooth]
  obtain ⟨e₁,e₂⟩ := areaPartner_rows P i v w
  exact ⟨congrArg (atPoint p.val) e₁,congrArg (atPoint p.val) e₂⟩

end Ricci5.Kummer.Variational
