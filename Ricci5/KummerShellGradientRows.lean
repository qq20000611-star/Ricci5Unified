import Ricci5.KummerShellInverseTransport
import Ricci5.KummerWindowGradientRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Identification of the scalar equation on the punctured lifts, including
the transition annulus where the background density is nonconstant. -/
noncomputable section
open Set Function Filter Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric ChartCompactness Wirtinger FibreWeight Schauder Annular HodgeAffine Concentration RealGeometry

theorem lift_gradient_rows (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (b : Tip) (s : Bool) {p : C2}
    (hl : lead s p≠0) (q : affineDomain) (hq : encodeFlat s p=q.val) :
    hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ (inLift (scalarGradient P (fun y => (f y:ℂ))) b s) p)=
      (0,((Forms.mongeLinear P f (chartParam b s q)/2:ℝ):ℂ)) := by
  let w := scalarGradient P (fun y => (f y:ℂ))
  let u := representative w (.cap b s)
  let Q := Radial.momentum P.a P.S (flatNorm p)
  let D := Radial.density P.a P.S (flatNorm p)
  have mem : encodeFlat s p∈(ChartIndex.cap b s).domain := hq ▸ q.property
  have d := ((scalarGradient_smooth P (realPotential_smooth hf) (.cap b s)) _ mem).contDiffAt
    ((ChartIndex.cap b s).domain_open.mem_nhds mem)
  have hw : DifferentiableAt ℝ u (encodeFlat s p) := d.differentiableAt (by simp)
  have pull := holomorphicPull_rows ((encode_analytic s hl).of_le le_top) hw (weights Q D (flatNorm p)) (Annular.basis p)
  dsimp only at pull
  have inv := push_cone_inverse P b s hl
  change gram (weights Q D (flatNorm p)) (fun l => fderiv ℂ (encodeFlat s) p (Annular.basis p l))=_ at inv
  rw [inv,hq] at pull
  have he := gradient_rows_eq_monge P hf ((ChartIndex.cap b s).atParam q) (mem_univ _)
  change hodgeRows (fun i j => (chartInverse P (.cap b s) i j).val q.val) (fderiv ℝ u q.val)=
      (0,((Forms.mongeLinear P f (chartParam b s q)/2:ℝ):ℂ)) at he
  rw [he] at pull
  change hodgeRows (gram (weights Q D (flatNorm p)) (Annular.basis p)) (fderiv ℝ (holomorphicPull (encodeFlat s) u) p)=_
  simpa only [mul_zero] using pull

theorem shell_scaled_gradient_rows (P : BackgroundScale) (δ : ℝ) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (b : Tip) (s : Bool) (r : ℝ) (z : C2) (x : E)
    (hl : lead s (r • location z x)≠0) (q : affineDomain) (hq : encodeFlat s (r • location z x)=q.val) (k : I) :
    (LocalPatch.shell b s r z).rows P δ (scalarGradient P (fun y => (f y:ℂ))) k x=
      r^2*multiplier r δ*(if k=0 then 2*Forms.mongeLinear P f (chartParam b s q) else 0) := by
  let w := scalarGradient P (fun y => (f y:ℂ))
  let p := r • location z x
  let t := multiplier r δ
  have he := lift_gradient_rows P hf b s hl q hq
  change r^2*output (hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ (t • inLift w b s) p)) k=_
  rw [fderiv_const_smul_field,Pi.smul_apply,hodge_jet_smul]
  change hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ (inLift w b s) p)=_ at he
  rw [he]
  unfold output
  change r^2*ComplexChart.realOutput ((1/2)*(t • (0:ℂ)),t • _) k=_
  simp only [smul_zero,mul_zero]
  rw [show ((0:ℂ),t • ((Forms.mongeLinear P f (chartParam b s q)/2:ℝ):ℂ))=
      t • ((0:ℂ),((Forms.mongeLinear P f (chartParam b s q)/2:ℝ):ℂ)) from by simp, real_output_smul,real_output_gradient,mul_assoc]

end Ricci5.Kummer.Variational
