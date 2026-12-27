import Ricci5.KummerScalarSchauder
import Ricci5.KummerMongePhysicalNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover the actual quadratic Monge--Ampère term from derivatives of the
real components of the complex gradient in holomorphic coordinates. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder RealGeometry Forms FibreWeight HodgeAffine ChartCompactness Wirtinger Concentration RadialHodge

theorem holPart_real_pair (D : C2 →L[ℝ] ℝ) (v : C2) :
    (covPair (holPart (Complex.ofRealCLM.comp D)) v).re=D v/2 := by
  have hv : v=v.1.re • ((1,0) : C2)+v.1.im • ((Complex.I,0) : C2)+
      v.2.re • ((0,1) : C2)+v.2.im • ((0,Complex.I) : C2) := by
    ext <;> simp [Complex.real_smul]
  have eqn := congrArg D hv
  simp only [map_add,map_smul,smul_eq_mul] at eqn
  rw [eqn]
  simp [holPart,covPair,axis,Complex.mul_re,Complex.mul_im,
    Prod.smul_mk]
  ring

theorem gradient_pair_germ (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved} (F : SurfaceFrame y) :
    ∀ᶠ q in 𝓝 F.parameter.val, ∀ v,
      (covPair (representative (scalarGradient P (fun z => (f z:ℂ))) F.index q) v).re=
        fderiv ℝ (inCoordinates F f) q v/2 := by
  let φ := inCoordinates F f
  have germ : chartValue F.index (fun z => (f z : ℂ))=ᶠ[𝓝 F.parameter.val] Complex.ofRealCLM ∘ φ :=
    chart_germ F _
  have sm := ((smooth_inCoordinates hf F).of_le (by simp : (1:WithTop ℕ∞)≤(⊤:ℕ∞))).eventually (by decide)
  filter_upwards [F.index.domain_open.mem_nhds F.parameter.property,germ.fderiv (𝕜:=ℝ),sm] with q hq he hφ
  intro v
  let a : F.index.domain := ⟨q,hq⟩
  rw [representative_at _ F.index a,scalarGradient_coeffs P (realPotential_smooth hf) (F.index.atParam a)]
  change (covPair (holPart (fderiv ℝ (chartValue F.index (fun z => (f z:ℂ))) q)) v).re=_
  rw [he,fderiv_comp q Complex.ofRealCLM.differentiableAt (hφ.differentiableAt (by norm_num)),Complex.ofRealCLM.fderiv]
  exact holPart_real_pair _ _

def complexMate : Fin 4 → Fin 4 := ![1,0,3,2]
def complexSign : Fin 4 → ℝ := ![1,-1,1,-1]

private theorem oriented_I (j : Fin 4) : Complex.I • oriented j=complexSign j • oriented (complexMate j) := by
  fin_cases j <;> simp [oriented,complexSign,complexMate,Prod.smul_mk]

/-- The first index of a jet is the covector component, its second the
direction of differentiation. Components of ∂f have half the real gradient. -/
def kahlerJet (A : FormEntries) : FormEntries := fun i j =>
  (complexSign i*A (complexMate i) j-complexSign j*A (complexMate j) i)/2

def ordinaryMap : E ≃L[ℝ] C2 := RealCoordinates.components.symm.toContinuousLinearEquiv

theorem ordinaryMap_apply (x : E) : ordinaryMap x=complexCoordinates x := rfl

theorem ordinaryMap_axis (j : Fin 4) : ordinaryMap (Pi.single j 1)=oriented j := by
  change ((⟨(Pi.single j 1 : Fin 4 → ℝ) 0, (Pi.single j 1 : Fin 4 → ℝ) 1⟩ : ℂ), (⟨(Pi.single j 1 : Fin 4 → ℝ) 2, (Pi.single j 1 : Fin 4 → ℝ) 3⟩ : ℂ))=oriented j
  fin_cases j <;> apply Prod.ext <;> apply Complex.ext <;> norm_num [Pi.single_apply,Fin.ext_iff,oriented]

theorem jet_pull_ddc {φ : C2 → ℝ} {q : E} (hφ : ContDiffAt ℝ (⊤:ℕ∞) φ (ordinaryMap q))
    (t : ℝ) (v : I → E → ℝ)
    (hv : ∀ j, v j=ᶠ[𝓝 q] fun x => t*(fderiv ℝ φ (ordinaryMap x) (oriented j)/2))
    (i j : Fin 4) :
    kahlerJet (fun k l => chartGrad v k l q) i j=t*(dOne (dc φ) (ordinaryMap q) ![oriented i,oriented j]) := by
  let D := fderiv ℝ (fderiv ℝ φ) (ordinaryMap q)
  have hd := (hφ.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).differentiableAt (by norm_num)
  have each (k l : Fin 4) : chartGrad v k l q=t*(D (oriented l) (oriented k)/2) := by
    let ev := ContinuousLinearMap.apply ℝ ℝ (oriented k)
    have H := ev.hasFDerivAt.comp q (hd.hasFDerivAt.comp q ordinaryMap.hasFDerivAt)
    have T := H.const_smul (t/2)
    change fderiv ℝ (v k) q (Pi.single l 1)=_
    rw [(hv k).fderiv_eq]
    have eqn : (fun x => t*(fderiv ℝ φ (ordinaryMap x) (oriented k)/2))=
        (t/2) • (ev ∘ fderiv ℝ φ ∘ ordinaryMap) := by
      funext x
      change t*(fderiv ℝ φ (ordinaryMap x) (oriented k)/2)=(t/2)*(fderiv ℝ φ (ordinaryMap x) (oriented k))
      ring
    rw [eqn,T.fderiv]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ordinaryMap_axis,ev,ContinuousLinearMap.apply_apply,smul_eq_mul,D]
    ring
  rw [kahlerJet,each,each,ddc_at hφ,oriented_I i,oriented_I j]
  simp only [map_smul,smul_eq_mul,D]
  ring

theorem jet_pfaffian {φ : C2 → ℝ} {q : E} (hφ : ContDiffAt ℝ (⊤:ℕ∞) φ (ordinaryMap q))
    (t : ℝ) (v : I → E → ℝ)
    (hv : ∀ j, v j=ᶠ[𝓝 q] fun x => t*(fderiv ℝ φ (ordinaryMap x) (oriented j)/2)) :
    entryPf (kahlerJet (fun k l => chartGrad v k l q))=t^2*formPf (dOne (dc φ) (ordinaryMap q)) := by
  simp only [entryPf,jet_pull_ddc hφ t v hv,formPf,pf]
  ring

/-- This cancellation includes the second derivative of any non-affine
holomorphic chart change, in particular the punctured Kummer blowdown chart. -/
theorem jet_pfaffian_chart {T : C2 → C2} {q : E} (hT : ContDiffAt ℂ ⊤ T (ordinaryMap q))
    {φ : C2 → ℝ} (hφ : ContDiffAt ℝ (⊤:ℕ∞) φ (T (ordinaryMap q)))
    (t : ℝ) (v : I → E → ℝ)
    (hv : ∀ j, v j=ᶠ[𝓝 q] fun x => t*(fderiv ℝ (φ ∘ T) (ordinaryMap x) (oriented j)/2)) :
    entryPf (kahlerJet (fun k l => chartGrad v k l q))=
      t^2*(fderiv ℝ T (ordinaryMap q)).toLinearMap.det*formPf (dOne (dc φ) (T (ordinaryMap q))) := by
  rw [jet_pfaffian (hφ.comp _ ((hT.restrict_scalars ℝ).of_le le_top)) t v hv]
  let J := fderiv ℝ T (ordinaryMap q)
  have eqn : formPf (dOne (dc (φ ∘ T)) (ordinaryMap q))=
      pf (fun u w => (dOne (dc φ) (T (ordinaryMap q))) ![u,w]) (J ∘ oriented) := by
    simp only [formPf,pf,Function.comp_apply,ddc_germ_pull hT hφ (Filter.EventuallyEq.rfl : φ ∘ T=ᶠ[𝓝 (ordinaryMap q)] φ ∘ T),J]
  rw [eqn,pf_under_map,mul_assoc]
  rfl

end Ricci5.Kummer.Variational
