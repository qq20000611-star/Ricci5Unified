import Ricci5.KummerAnnularWirtinger
import Ricci5.KummerAnnularInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Differentiation of the weighted inverse on the punctured cover.  The
radial potential gives the cancellation even in the cutoff region where
the density is variable. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric HodgeAffine Wirtinger ChartCompactness Radial

def transverseTensor (p : C2) (i j : Fin 2) : ℂ :=
  (flatNorm p:ℂ)*delta i j-component p i*star (component p j)

def cofactor (A P : ℝ → ℝ) (p : C2) (i j : Fin 2) : ℂ :=
  (A (flatNorm p):ℂ)*delta i j+(P (flatNorm p):ℂ)*transverseTensor p i j

private theorem radius_diff (p : C2) : DifferentiableAt ℝ (fun z => (flatNorm z:ℂ)) p :=
  Complex.ofRealCLM.differentiableAt.comp p (flatNorm_smooth.differentiable (by simp) p)

private theorem tensor_diff (p : C2) (i j : Fin 2) : DifferentiableAt ℝ (fun z => transverseTensor z i j) p :=
  ((radius_diff p).mul (differentiableAt_const _)).sub ((component_diff i p).mul
    (Complex.conjCLE.differentiableAt.comp p (component_diff j p)))

theorem bar_tensor (p : C2) (i j : Fin 2) :
    bar j (fun z => transverseTensor z i j) p=component p j*delta i j-component p i := by
  unfold transverseTensor
  rw [bar_sub j (f:=fun z => (flatNorm z:ℂ)*delta i j) (g:=fun z => component z i*star (component z j)) ((radius_diff p).mul (differentiableAt_const (delta i j))) ((component_diff i p).mul
    (Complex.conjCLE.differentiableAt.comp p (component_diff j p))),
    bar_mul j (radius_diff p) (differentiableAt_const (delta i j)),
    bar_mul j (g:=fun z => star (component z j)) (component_diff i p) (Complex.conjCLE.differentiableAt.comp p (component_diff j p))]
  rw [bar_radius,bar_const,bar_coord,bar_conj]
  simp [delta]

private theorem radial_diff {g : ℝ → ℝ} {p : C2} (hg : DifferentiableAt ℝ g (flatNorm p)) :
    DifferentiableAt ℝ (fun z => (g (flatNorm z):ℂ)) p :=
  Complex.ofRealCLM.differentiableAt.comp p (hg.comp p (flatNorm_smooth.differentiable (by simp) p))

private theorem cofactor_diff {A P : ℝ → ℝ} {p : C2}
    (ha : DifferentiableAt ℝ A (flatNorm p)) (hp : DifferentiableAt ℝ P (flatNorm p)) (i j : Fin 2) :
    DifferentiableAt ℝ (fun z => cofactor A P z i j) p :=
  ((radial_diff ha).mul (differentiableAt_const _)).add ((radial_diff hp).mul (tensor_diff p i j))

theorem cofactor_divergence {A P : ℝ → ℝ} {p : C2} {c : ℝ}
    (hA : HasDerivAt A (P (flatNorm p)) (flatNorm p)) (hP : HasDerivAt P c (flatNorm p)) (i : Fin 2) :
    ∑ j, bar j (fun z => cofactor A P z i j) p=0 := by
  have e (j : Fin 2) : bar j (fun z => cofactor A P z i j) p=
      (P (flatNorm p):ℂ)*component p j*delta i j+(c:ℂ)*component p j*transverseTensor p i j+
      (P (flatNorm p):ℂ)*(component p j*delta i j-component p i) := by
    unfold cofactor
    rw [bar_add j (f:=fun z => (A (flatNorm z):ℂ)*delta i j) (g:=fun z => (P (flatNorm z):ℂ)*transverseTensor z i j) ((radial_diff hA.differentiableAt).mul (differentiableAt_const (delta i j)))
        ((radial_diff hP.differentiableAt).mul (tensor_diff p i j)),
      bar_mul j (radial_diff hA.differentiableAt) (differentiableAt_const (delta i j)),
      bar_mul _ (radial_diff hP.differentiableAt) (tensor_diff p i j),
      bar_radial hA,bar_radial hP,bar_tensor,bar_const]
    ring
  simp only [e,Fin.sum_univ_two]
  have b : (flatNorm p:ℂ)=star p.1*p.1+star p.2*p.2 := by simp [flatNorm,Complex.normSq_eq_conj_mul_self]
  fin_cases i <;> simp [transverseTensor,b,delta,component] <;> ring

def radialA (a S b : ℝ) := momentum a S b/b
def radialP (a S b : ℝ) := density a S b/momentum a S b-momentum a S b/b^2
def densityMatrix (a S : ℝ) (p : C2) (i j : Fin 2) := (density a S (flatNorm p):ℂ)*physicalInverse a S p i j

theorem density_diff (a : ℝ) {S b : ℝ} (hS : 0<S) (hb : 0<b) : DifferentiableAt ℝ (density a S) b := by
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (deriv cutoff) := ContDiff.deriv' (by simpa using cutoff_smooth)
  unfold density
  exact (differentiableAt_const _).add (((differentiableAt_const _).div ((differentiableAt_const _).mul differentiableAt_id)
    (mul_ne_zero (mul_ne_zero (by norm_num) hS.ne') hb.ne')).mul
      ((hχ.differentiable (by simp) _).comp b (differentiableAt_id.div_const S)))

private theorem radialP_diff (a : ℝ) {S b : ℝ} (hS : 0<S) (hb : 0<b) : DifferentiableAt ℝ (radialP a S) b := by
  have hq := (momentum_derivative a hS hb).differentiableAt
  exact ((density_diff a hS hb).div hq (momentum_pos a S hb).ne').sub (hq.div (differentiableAt_id.pow 2)
    (pow_ne_zero 2 hb.ne'))

theorem densityMatrix_eq (a S : ℝ) {p : C2} (hb : 0<flatNorm p) (hD : density a S (flatNorm p)≠0) (i j : Fin 2) :
    densityMatrix a S p i j=(1/2:ℂ)*cofactor (radialA a S) (radialP a S) p i j := by
  let b:=flatNorm p
  let Q:=momentum a S b
  let D:=density a S b
  let U:=component p i*star (component p j)
  let V:=component (transverse p) i*star (component (transverse p) j)
  have hb' : (b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hq' : (Q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (momentum_pos a S hb).ne'
  have hd' : (D:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD
  have hv : V+U=(b:ℂ)*delta i j := by
    rw [show V+U=_ from frame_flat p i j]
    by_cases e : i=j <;> simp [e,delta,b]
  have eδ : delta i j=(V+U)/(b:ℂ) := (eq_div_iff hb').mpr ((mul_comm _ _).trans hv.symm)
  have eT : transverseTensor p i j=V := by change (b:ℂ)*delta i j-U=V; rw [←hv]; ring
  simp only [densityMatrix,physicalInverse,halfInverse,gram,Fin.sum_univ_two,cofactor,eT]
  change (D:ℂ)*(((1/(2*Q):ℝ):ℂ)*component (transverse p) i*star (component (transverse p) j)+
    ((Q/(2*D*b^2):ℝ):ℂ)*component p i*star (component p j))=
    (1/2:ℂ)*(((Q/b:ℝ):ℂ)*delta i j+((D/Q-Q/b^2:ℝ):ℂ)*V)
  rw [mul_assoc (((1/(2*Q):ℝ):ℂ)),mul_assoc (((Q/(2*D*b^2):ℝ):ℂ)),eδ]
  change (D:ℂ)*(((1/(2*Q):ℝ):ℂ)*V+((Q/(2*D*b^2):ℝ):ℂ)*U)=_
  push_cast
  field_simp [hb',hq',hd']
  ring

private theorem matrix_germ (a : ℝ) {S : ℝ} (hS : 0<S) {p : C2} (hb : 0<flatNorm p)
    (hD : density a S (flatNorm p)≠0) (i j : Fin 2) :
    (fun z => densityMatrix a S z i j) =ᶠ[𝓝 p] fun z => (1/2:ℂ)*cofactor (radialA a S) (radialP a S) z i j := by
  have H := (density_diff a hS hb).continuousAt.comp flatNorm_smooth.continuous.continuousAt
  filter_upwards [continuousAt_const.eventually_lt flatNorm_smooth.continuous.continuousAt hb,H.eventually_ne hD] with z hz hd
  exact densityMatrix_eq a S hz hd i j

theorem densityMatrix_diff (a : ℝ) {S : ℝ} (hS : 0<S) {p : C2} (hb : 0<flatNorm p)
    (hD : density a S (flatNorm p)≠0) (i j : Fin 2) : DifferentiableAt ℝ (fun z => densityMatrix a S z i j) p :=
  ((differentiableAt_const _).mul (cofactor_diff (potential_slope_derivative a hS hb).differentiableAt
    (radialP_diff a hS hb) i j)).congr_of_eventuallyEq (matrix_germ a hS hb hD i j)

theorem densityMatrix_divergence (a : ℝ) {S : ℝ} (hS : 0<S) {p : C2} (hb : 0<flatNorm p)
    (hD : density a S (flatNorm p)≠0) (i : Fin 2) :
    ∑ j, bar j (fun z => densityMatrix a S z i j) p=0 := by
  have ht (j : Fin 2) : bar j (fun z => densityMatrix a S z i j) p=
      (1/2:ℂ)*bar j (fun z => cofactor (radialA a S) (radialP a S) z i j) p := by
    have e := (matrix_germ a hS hb hD i j).fderiv_eq (𝕜:=ℝ)
    change bar j (fun z => densityMatrix a S z i j) p=_
    rw [show bar j (fun z => densityMatrix a S z i j) p=bar j
      (fun z => (1/2:ℂ)*cofactor (radialA a S) (radialP a S) z i j) p from by simp only [bar,e]]
    rw [bar_mul j (g:=fun z => cofactor (radialA a S) (radialP a S) z i j) (differentiableAt_const (1/2:ℂ)) (cofactor_diff (potential_slope_derivative a hS hb).differentiableAt
      (radialP_diff a hS hb) i j),bar_const,zero_mul,zero_add]
  simp only [ht,←Finset.mul_sum]
  rw [cofactor_divergence (A:=radialA a S) (P:=radialP a S) (potential_slope_derivative a hS hb)
    (radialP_diff a hS hb).hasDerivAt,mul_zero]

end Ricci5.Kummer.Annular
