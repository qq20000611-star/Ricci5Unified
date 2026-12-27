import Ricci5.KummerRealTangent
import Ricci5.KummerMetricMeasure

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The real part of the Hermitian Kummer metric, on the real tangent bundle.
Its pairing is smooth on arbitrary local smooth tangent fields. -/
noncomputable section
open Bundle Set Filter Function Topology
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm

def pairing (P : BackgroundScale) (y : Resolved) (v w : TangentSpace realModel y) : ℝ :=
  (P.metric y (complexTangent y v) (complexTangent y w)).re

theorem pairing_symm (P : BackgroundScale) (y : Resolved) (v w : TangentSpace realModel y) :
    pairing P y v w = pairing P y w v := by
  simpa only [pairing,Complex.star_def,Complex.conj_re] using congrArg Complex.re
    (P.metric_hermitian y (complexTangent y v) (complexTangent y w) 0 0).2.2

theorem pairing_add (P : BackgroundScale) (y : Resolved) (u v w : TangentSpace realModel y) :
    pairing P y u (v+w) = pairing P y u v + pairing P y u w := by
  simp only [pairing,map_add,(P.metric_hermitian y _ _ _ 0).1,Complex.add_re]

theorem pairing_smul (P : BackgroundScale) (y : Resolved) (c : ℝ) (u v : TangentSpace realModel y) :
    pairing P y u (c • v) = c • pairing P y u v := by
  simp only [pairing,map_smul,←Complex.coe_smul,(P.metric_hermitian y _ _ 0 (c : ℂ)).2.1,
    Complex.re_ofReal_mul,smul_eq_mul]

theorem pairing_pos (P : BackgroundScale) (y : Resolved) (v : TangentSpace realModel y) (hv : v ≠ 0) :
    0 < pairing P y v v := P.metric_positive y ((complexTangent y).map_ne_zero_iff.mpr hv)

def bilinear (P : BackgroundScale) (y : Resolved) :
    TangentSpace realModel y →L[ℝ] TangentSpace realModel y →L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (TangentSpace realModel y) := inferInstanceAs (FiniteDimensional ℝ R4)
  let b := LinearMap.mk₂ ℝ (pairing P y)
    (fun u v w => by rw [pairing_symm, pairing_add, pairing_symm P y w u, pairing_symm P y w v])
    (fun c u v => by rw [pairing_symm, pairing_smul, pairing_symm P y v u])
    (pairing_add P y) (fun c u v => pairing_smul P y c u v)
  exact LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp b)

@[simp] theorem bilinear_apply (P : BackgroundScale) (y : Resolved) (v w : TangentSpace realModel y) :
    bilinear P y v w = pairing P y v w := rfl

/-- Express a smooth local vector field in one fixed holomorphic chart, using
its real differential; the coordinate vector is smooth near the base point. -/
theorem vector_coordinates_smoothAt {y : Resolved} (F : SurfaceFrame y)
    (V : (x : Resolved) → TangentSpace realModel x)
    (hv : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun x => (⟨x,V x⟩ : TangentBundle realModel Resolved)) y) :
    ContMDiffAt realModel complexCoordinatesModel (⊤ : ℕ∞)
      (fun x => mfderiv realModel complexCoordinatesModel F.chart x (V x)) y := by
  let S := F.chart.source
  let s : Resolved → TangentBundle realModel Resolved := fun x => ⟨x,V x⟩
  have h₁ := (realChart_smooth F).contMDiffOn_tangentMapWithin (m:=(⊤ : ℕ∞)) (by simp)
    F.chart.open_source.uniqueMDiffOn
  have ho : IsOpen ((fun p : TangentBundle realModel Resolved => p.1) ⁻¹' S) :=
    F.chart.open_source.preimage (FiberBundle.continuous_proj (F:=R4) (E:=TangentSpace realModel))
  have h₂ := (h₁.contMDiffAt (ho.mem_nhds (show s y ∈ _ from F.in_source))).comp y hv
  have h₃ := (contMDiff_snd_tangentBundle_modelSpace C2 complexCoordinatesModel).contMDiffAt.comp y h₂
  apply h₃.congr_of_eventuallyEq
  filter_upwards [F.chart.open_source.mem_nhds F.in_source] with x hx
  change mfderiv realModel complexCoordinatesModel F.chart x (V x) =
    mfderivWithin realModel complexCoordinatesModel F.chart F.chart.source x (V x)
  rw [mfderivWithin_of_mem_nhds (F.chart.open_source.mem_nhds hx)]

/-- Smoothness can be tested on local tangent fields and holds at the
exceptional divisor as well as off it. -/
theorem pairing_smoothAt (P : BackgroundScale) (y : Resolved)
    (V W : (x : Resolved) → TangentSpace realModel x)
    (hv : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun x => (⟨x,V x⟩ : TangentBundle realModel Resolved)) y)
    (hw : ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun x => (⟨x,W x⟩ : TangentBundle realModel Resolved)) y) :
    ContMDiffAt realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (fun x => pairing P x (V x) (W x)) y := by
  let F := P.frame y
  letI : Nonempty F.index.domain := ⟨F.parameter⟩
  obtain ⟨k,hk,rep⟩ := P.metric_smooth_coordinates F.index
  have hp := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)
  have hc := hp.prodMk_space ((vector_coordinates_smoothAt F V hv).prodMk_space
    (vector_coordinates_smoothAt F W hw))
  have hfun : ContDiff ℝ (⊤ : ℕ∞) (fun p => (k p).re) := Complex.reCLM.contDiff.comp hk
  apply (hfun.contDiffAt.contMDiffAt.comp y hc).congr_of_eventuallyEq
  filter_upwards [F.chart.open_source.mem_nhds F.in_source,
    (F.index.active_open P.S).mem_nhds (P.frame_active y)] with x hx ha
  obtain ⟨p,rfl⟩ := F.index.source_rep hx
  let E := F.index.atParam p
  have hr (t : TangentSpace realModel (F.index.param p)) :
      E.components.symm (mfderiv realModel complexCoordinatesModel F.chart (F.index.param p) t) =
        complexTangent _ t :=
    (E.components.symm_apply_eq).mpr (complexTangent_in_chart E t).symm
  change (P.metric _ _ _).re = (k (_,_,_)).re
  rw [←hr (V _),←hr (W _),show F.chart (F.index.param p) = p.val from F.index.chart_param p]
  exact congrArg Complex.re (rep p ha _ _)

end Ricci5.Kummer.RealGeometry
