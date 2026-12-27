import Ricci5.KummerAnnularDivergence

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A radial right inverse for the physical Hodge rows on a punctured
Kummer lift. The flux variable is normalized so its ordinary derivative
is twice the physical volume density times the squared radius and source. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric HodgeAffine Wirtinger ChartCompactness Annular Radial

def field (f : ℝ → ℝ) (p : C2) : C2 :=
  ((f (flatNorm p) : ℂ) * star p.1, (f (flatNorm p) : ℂ) * star p.2)

theorem component_field (f : ℝ → ℝ) (p : C2) (i : Fin 2) :
    component (field f p) i = (f (flatNorm p) : ℂ) * star (component p i) := by
  fin_cases i <;> rfl

private theorem radial_diff {f : ℝ → ℝ} {p : C2} (hf : DifferentiableAt ℝ f (flatNorm p)) :
    DifferentiableAt ℝ (fun z => (f (flatNorm z) : ℂ)) p :=
  Complex.ofRealCLM.differentiableAt.comp p (hf.comp p (flatNorm_smooth.differentiable (by simp) p))

theorem field_diff {f : ℝ → ℝ} {p : C2} (hf : DifferentiableAt ℝ f (flatNorm p)) :
    DifferentiableAt ℝ (field f) p :=
  ((radial_diff hf).mul (Complex.conjCLE.differentiableAt.comp p differentiableAt_fst)).prodMk
    ((radial_diff hf).mul (Complex.conjCLE.differentiableAt.comp p differentiableAt_snd))

theorem hol_from_bar {w : C2 → C2} {p : C2} (hw : DifferentiableAt ℝ w p) (i j : Fin 2) :
    wirtingerJet false i j (fderiv ℝ w p) = star (bar i (fun z => star (component (w z) j)) p) := by
  let g : C2 →L[ℝ] ℂ := if j=0 then ContinuousLinearMap.fst ℝ ℂ ℂ else ContinuousLinearMap.snd ℝ ℂ ℂ
  have ge (v : C2) : g v=component v j := by fin_cases j <;> rfl
  have d := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p (g.hasFDerivAt.comp p hw.hasFDerivAt)
  have eqn : (fun z => star (component (w z) j)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ g ∘ w := funext fun z => by
    exact congrArg star (ge (w z)).symm
  rw [eqn]
  simp only [bar, d.fderiv, ContinuousLinearMap.comp_apply, ge, wirtingerJet, sign]
  simp [star_mul']

theorem curl_zero {f : ℝ → ℝ} {p : C2} {c : ℝ} (hf : HasDerivAt f c (flatNorm p))
    (A : Fin 2 → Fin 2 → ℂ) : (hodgeRows A (fderiv ℝ (field f) p)).1=0 := by
  have J (i j : Fin 2) : wirtingerJet false i j (fderiv ℝ (field f) p) =
      star ((c:ℂ)*component p i*component p j) := by
    rw [hol_from_bar (field_diff hf.differentiableAt)]
    have e : (fun z => star (component (field f z) j)) =
        fun z => (f (flatNorm z):ℂ)*component z j := by
      funext z
      simp [component_field,star_mul']
    rw [e,bar_mul i (radial_diff hf.differentiableAt) (component_diff j p),bar_radial hf,bar_coord]
    simp
  change _ - _ = 0
  rw [J,J]
  exact sub_eq_zero.mpr (congrArg star (by ring))

def slope (a S : ℝ) (J : ℝ → ℝ) (x : ℝ) := J x/(x*momentum a S x)

def solution (a S : ℝ) (J : ℝ → ℝ) := field (slope a S J)

private theorem radial_flux (a S : ℝ) (J : ℝ → ℝ) {p : C2} (hx : 0<flatNorm p)
    (hD : density a S (flatNorm p)≠0) (j : Fin 2) :
    flux a S (solution a S J) j p=
      ((J (flatNorm p)/(2*(flatNorm p)^2):ℝ):ℂ)*star (component p j) := by
  let x := flatNorm p
  let Q := momentum a S x
  let D := density a S x
  have perp : ∑ i : Fin 2, component (transverse p) i * star (component p i)=0 := by
    simp [Fin.sum_univ_two,component,transverse]; ring
  have rad : ∑ i : Fin 2, component p i * star (component p i)=(x:ℂ) := by
    simp [Fin.sum_univ_two,component,x,flatNorm,Complex.normSq_eq_conj_mul_self]; ring
  have H : ∀ i : Fin 2, densityMatrix a S p i j*component (solution a S J p) i =
      ((D:ℂ)*(slope a S J x:ℂ)*(1/(2*Q):ℝ)*star (component (transverse p) j))*
        (component (transverse p) i*star (component p i))+
      ((D:ℂ)*(slope a S J x:ℂ)*(Q/(2*D*x^2):ℝ)*star (component p j))*
        (component p i*star (component p i)) := by
    intro i
    simp only [solution,component_field,densityMatrix,physicalInverse,halfInverse,gram,Fin.sum_univ_two]
    change (D:ℂ)*(((1/(2*Q):ℝ):ℂ)*_*_+((Q/(2*D*x^2):ℝ):ℂ)*_*_)*_=_
    simp only [show basis p 0=transverse p from rfl, show basis p 1=p from rfl, x]
    ring
  simp only [flux,H,Finset.sum_add_distrib,← Finset.mul_sum,perp,rad,mul_zero,zero_add]
  have nx : (x:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have nq : (Q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (momentum_pos a S hx).ne'
  have nd : (D:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD
  change _=((J x/(2*x^2):ℝ):ℂ)*_
  simp only [slope]
  push_cast
  change (D:ℂ)*((J x:ℂ)/((x:ℂ)*(Q:ℂ)))*((Q:ℂ)/(2*(D:ℂ)*(x:ℂ)^2))*_*x=_
  field_simp [nx,nq,nd]

/-- Both complex equations of the four-real-row operator hold for this
explicit covector. Positivity and differentiability are pointwise. -/
theorem physical_rows {a S : ℝ} (hS : 0<S) {J : ℝ → ℝ} {p : C2} {j' : ℝ}
    (hx : 0<flatNorm p) (hD : density a S (flatNorm p)≠0)
    (hJ : HasDerivAt J j' (flatNorm p)) :
    hodgeRows (physicalInverse a S p) (fderiv ℝ (solution a S J) p) =
      (0, ((j'/(2*flatNorm p*density a S (flatNorm p)):ℝ):ℂ)) := by
  let x := flatNorm p
  have hf := hJ.div ((hasDerivAt_id x).mul (momentum_derivative a hS hx))
    (mul_ne_zero hx.ne' (momentum_pos a S hx).ne')
  apply Prod.ext
  · exact curl_zero (f:=slope a S J) hf _
  have hw : DifferentiableAt ℝ (solution a S J) p := field_diff (f:=slope a S J) hf.differentiableAt
  let k (s:ℝ) := J s/(2*s^2)
  have hk : HasDerivAt k (j'/(2*x^2)-J x/x^3) x := by
    convert hJ.div (((hasDerivAt_id x).pow 2).const_mul 2) (by positivity : 2*x^2≠0) using 1
    · funext y; simp [k,Pi.div_def,Pi.pow_def]
    · simp only [Pi.pow_apply,Pi.pow_def,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,one_mul,mul_one,x]
      field_simp [hx.ne'] <;> ring
  have eg (i : Fin 2) : flux a S (solution a S J) i =ᶠ[𝓝 p]
      fun z => (k (flatNorm z):ℂ)*star (component z i) := by
    have cd := (density_diff a hS hx).continuousAt.comp flatNorm_smooth.continuous.continuousAt
    filter_upwards [continuousAt_const.eventually_lt flatNorm_smooth.continuous.continuousAt hx,
      cd.eventually_ne hD] with z hz hd
    exact radial_flux a S J hz hd i
  have part (i : Fin 2) : bar i (flux a S (solution a S J) i) p =
      ((j'/(2*x^2)-J x/x^3:ℝ):ℂ)*component p i*star (component p i)+(k x:ℂ) := by
    have eqd := (eg i).fderiv_eq (𝕜:=ℝ)
    rw [show bar i (flux a S (solution a S J) i) p =
      bar i (fun z => (k (flatNorm z):ℂ)*star (component z i)) p from by simp only [bar,eqd]]
    rw [bar_mul i (g:=fun z => star (component z i)) (radial_diff (f:=k) hk.differentiableAt) (Complex.conjCLE.differentiableAt.comp p (component_diff i p)),
      bar_radial hk,bar_conj]
    simp [delta,x]
  have e := flux_identity hS hx hD hw
  simp only [Fin.sum_univ_two,part] at e
  have r : component p 0*star (component p 0)+component p 1*star (component p 1)=(x:ℂ) := by
    simp [x,component,flatNorm,Complex.normSq_eq_conj_mul_self]; ring
  have v : ((j'/(2*x^2)-J x/x^3:ℝ):ℂ)*(x:ℂ)+2*(k x:ℂ)=
      (density a S x:ℂ)*(hodgeRows (physicalInverse a S p) (fderiv ℝ (solution a S J) p)).2 := by
    rw [← e]
    linear_combination ((j'/(2*x^2)-J x/x^3:ℝ):ℂ)*(-r)
  have nd := Complex.ofReal_ne_zero.mpr hD
  apply (mul_left_cancel₀ nd)
  rw [← v]
  dsimp only [k,x]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hx.ne',nd]
  ring

end Ricci5.Kummer.RadialHodge
