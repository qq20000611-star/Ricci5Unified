import Ricci5.KummerAnnularCofactor
import Ricci5.KummerAnnularChartRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In the flat coordinates the determinant is D. The flux of the dual
vector has divergence 4 D Re(G), including the derivatives of the density
in the transition annulus. -/
noncomputable section
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric HodgeAffine Wirtinger ChartCompactness Radial

theorem pairing_determinant {Q D : ℝ} (hQ : Q≠0) {p : C2} (hb : 0<flatNorm p) :
    pairing Q D p (axis 0) (axis 0)*pairing Q D p (axis 1) (axis 1)-
    pairing Q D p (axis 0) (axis 1)*pairing Q D p (axis 1) (axis 0)=(D:ℂ) := by
  let c : ℂ := (Q/(flatNorm p)^2:ℝ)
  let e : ℂ := (D/Q:ℝ)
  have eqn : pairing Q D p (axis 0) (axis 0)*pairing Q D p (axis 1) (axis 1)-
      pairing Q D p (axis 0) (axis 1)*pairing Q D p (axis 1) (axis 0)=c*e*(flatNorm p:ℂ)^2 := by
    have ax₀ : axis 0=((1,0):C2) := rfl
    have ax₁ : axis 1=((0,1):C2) := rfl
    simp only [pairing,ax₀,ax₁,area,radialLinear,mul_zero,mul_one,sub_zero,zero_sub,
      add_zero,zero_add,star_neg,star_star,flatNorm,Complex.ofReal_add,Complex.normSq_eq_conj_mul_self]
    change (c*_*_+e*_*_)*(c*_*_+e*_*_)-(c*_*_+e*_*_)*(c*_*_+e*_*_)=
      c*e*(star p.1*p.1+star p.2*p.2)^2
    ring
  rw [eqn]
  dsimp [c,e]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hb.ne',Complex.ofReal_ne_zero.mpr hQ]

def flux (a S : ℝ) (w : C2 → C2) (j : Fin 2) (p : C2) := ∑ i, densityMatrix a S p i j*component (w p) i

private theorem flux_diff {a S : ℝ} (hS : 0<S) {w : C2 → C2} {p : C2} (hb : 0<flatNorm p)
    (hD : density a S (flatNorm p)≠0) (hw : DifferentiableAt ℝ w p) (j : Fin 2) :
    DifferentiableAt ℝ (flux a S w j) p := by
  change DifferentiableAt ℝ (fun z => ∑ i, densityMatrix a S z i j*component (w z) i) p
  simp only [Fin.sum_univ_two]
  exact ((densityMatrix_diff a hS hb hD 0 j).mul ((component_diff 0 _).comp p hw)).add
    ((densityMatrix_diff a hS hb hD 1 j).mul ((component_diff 1 _).comp p hw))

theorem flux_identity {a S : ℝ} (hS : 0<S) {w : C2 → C2} {p : C2} (hb : 0<flatNorm p)
    (hD : density a S (flatNorm p)≠0) (hw : DifferentiableAt ℝ w p) :
    ∑ j, bar j (flux a S w j) p=(density a S (flatNorm p):ℂ)*
      (hodgeRows (physicalInverse a S p) (fderiv ℝ w p)).2 := by
  let f (i j : Fin 2) (z : C2) := densityMatrix a S z i j*component (w z) i
  have df (i j : Fin 2) : DifferentiableAt ℝ (f i j) p :=
    (densityMatrix_diff a hS hb hD i j).mul ((component_diff i _).comp p hw)
  have e (i j : Fin 2) : bar j (f i j) p=bar j (fun z => densityMatrix a S z i j) p*component (w p) i+
      densityMatrix a S p i j*wirtingerJet true j i (fderiv ℝ w p) := by
    unfold f
    rw [bar_mul j (g:=fun z => component (w z) i) (densityMatrix_diff a hS hb hD i j) ((component_diff i _).comp p hw),
      bar_component hw]
  have fl (j : Fin 2) : flux a S w j=fun z => f 0 j z+f 1 j z := by funext z; simp [flux,f,Fin.sum_univ_two]
  have zero₀ := densityMatrix_divergence a hS hb hD 0
  have zero₁ := densityMatrix_divergence a hS hb hD 1
  simp only [Fin.sum_univ_two,densityMatrix] at zero₀ zero₁
  simp only [fl,bar_add _ (df 0 _) (df 1 _),e,hodgeRows,Fin.sum_univ_two,densityMatrix]
  linear_combination component (w p) 0 * zero₀ + component (w p) 1 * zero₁

theorem inverse_hermitian (Q D : ℝ) (p : C2) (i j : Fin 2) :
    star (halfInverse Q D p i j)=halfInverse Q D p j i := by
  simp [halfInverse,gram,Fin.sum_univ_two,star_mul']
  ring

def volumeSharp (a S : ℝ) (w : C2 → C2) (p : C2) : C2 := density a S (flatNorm p) •
  sharp (momentum a S (flatNorm p)) (density a S (flatNorm p)) p (w p)

theorem volumeSharp_flux (a S : ℝ) (w : C2 → C2) (j : Fin 2) (p : C2) :
    component (volumeSharp a S w p) j=2*star (flux a S w j p) := by
  have h (k : ℝ) (z : C2) : component (k • z) j=(k:ℂ)*component z j := by
    fin_cases j <;> simp [component,Complex.real_smul]
  simp only [volumeSharp,h,sharp_matrix,flux,Fin.sum_univ_two,densityMatrix,physicalInverse,
    star_add,star_mul',inverse_hermitian,Complex.star_def,Complex.conj_ofReal]
  ring

def realDiv (X : C2 → C2) (p : C2) : ℝ := ∑ j, (((fderiv ℝ (fun z => component (X z) j) p) (axis j)).re+
    ((fderiv ℝ (fun z => component (X z) j) p) (Complex.I • axis j)).im)

private theorem div_conj {f : C2 → ℂ} {p : C2} (hf : DifferentiableAt ℝ f p) (j : Fin 2) :
    ((fderiv ℝ (fun z => 2*star (f z)) p) (axis j)).re+
      ((fderiv ℝ (fun z => 2*star (f z)) p) (Complex.I • axis j)).im=4*(bar j f p).re := by
  have hd := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p hf.hasFDerivAt).const_mul (2:ℂ)
  rw [show fderiv ℝ (fun z => 2*star (f z)) p=_ from hd.fderiv]
  simp [bar,Complex.mul_re,Complex.mul_im,Complex.conjCLE_apply]
  ring

def codifferential (a S : ℝ) (w : C2 → C2) (p : C2) :=
  -realDiv (volumeSharp a S w) p/density a S (flatNorm p)

theorem codifferential_eq {a S : ℝ} (hS : 0<S) {w : C2 → C2} {p : C2} (hb : 0<flatNorm p)
    (hD : density a S (flatNorm p)≠0) (hw : DifferentiableAt ℝ w p) :
    codifferential a S w p= -4*(hodgeRows (physicalInverse a S p) (fderiv ℝ w p)).2.re := by
  have hf := congrArg Complex.re (flux_identity hS hb hD hw)
  simp only [Fin.sum_univ_two,Complex.add_re,Complex.re_ofReal_mul] at hf
  have e (j : Fin 2) : (fun z => component (volumeSharp a S w z) j)=fun z => 2*star (flux a S w j z) :=
    funext (volumeSharp_flux a S w j)
  simp only [codifferential,realDiv,e,div_conj (flux_diff hS hb hD hw _),Fin.sum_univ_two]
  apply (div_eq_iff hD).mpr
  linear_combination -4*hf

end Ricci5.Kummer.Annular
