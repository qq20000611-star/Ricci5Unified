import Ricci5.EguchiHansonExhaustion
import Ricci5.KummerExceptionalPeriod
import Ricci5.EguchiHansonTensorModes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The infinitesimal scale variation in the smooth affine charts of O(-2).
The area variable is t = a² and the affine, or blowdown, coordinate is
held fixed when it is differentiated. -/
noncomputable section
open Set Filter Topology MeasureTheory Matrix
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric

def momentum (t : ℝ) (p : C2) := Real.sqrt (t^2+fibreSquare p)
def metricSquare (t : ℝ) (p v : C2) := CapMetric.energy (momentum t p) 1 p v
def variationRate (t : ℝ) (p : C2) := t/(t^2+fibreSquare p)
def variation (t : ℝ) (p v : C2) := variationRate t p*
    (momentum t p/(CapMetric.weight p.1)^2*Complex.normSq v.1-
      1/(4*momentum t p)*Complex.normSq (vertical p v))

theorem momentum_pos {t : ℝ} (ht : 0<t) (p : C2) : 0<momentum t p :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (fibreSquare_nonneg p))

theorem momentum_sq {t : ℝ} (p : C2) : (momentum t p)^2=t^2+fibreSquare p :=
  Real.sq_sqrt (add_nonneg (sq_nonneg t) (fibreSquare_nonneg p))

private theorem denom_pos {t : ℝ} (ht : 0<t) (p : C2) : 0<t^2+fibreSquare p :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (fibreSquare_nonneg p)

theorem momentum_deriv {t : ℝ} (ht : 0<t) (p : C2) :
    HasDerivAt (fun u => momentum u p) (t/momentum t p) t := by
  have h := (((hasDerivAt_id t).pow 2).add_const (fibreSquare p)).sqrt (denom_pos ht p).ne'
  change HasDerivAt (fun u : ℝ => Real.sqrt (u^2+fibreSquare p)) (t/momentum t p) t
  have e : (2:ℝ)*t/(2*momentum t p)=t/momentum t p := by ring
  simpa [Pi.pow_apply,id_eq,momentum] using (show HasDerivAt (fun u : ℝ => Real.sqrt (u^2+fibreSquare p)) (2*t/(2*momentum t p)) t from by
    simpa [Pi.pow_apply,id_eq,momentum] using h) |>.congr_deriv e

theorem parameter_derivative {t : ℝ} (ht : 0<t) (p v : C2) :
    HasDerivAt (fun u => metricSquare u p v) (variation t p v) t := by
  have h := momentum_deriv ht p
  let m := momentum t p
  have hm : m≠0 := (momentum_pos ht p).ne'
  have hw := (CapMetric.weight_pos p.1).ne'
  have hinv := (hasDerivAt_const t (1:ℝ)).div (h.const_mul 4) (by change 4*m≠0; positivity)
  have df := ((h.div_const ((CapMetric.weight p.1)^2)).mul_const (Complex.normSq v.1)).add
    (hinv.mul_const (Complex.normSq (vertical p v)))
  change HasDerivAt (fun u => momentum u p/(CapMetric.weight p.1)^2*Complex.normSq v.1+
    1/(4*momentum u p)*Complex.normSq (vertical p v)) _ t
  apply df.congr_deriv
  unfold variation variationRate; rw [←momentum_sq p]
  change _=t/m^2*(m/(CapMetric.weight p.1)^2*Complex.normSq v.1-1/(4*m)*Complex.normSq (vertical p v))
  change t/m/(CapMetric.weight p.1)^2*Complex.normSq v.1+
    ((0*(4*m)-1*(4*(t/m)))/(4*m)^2)*Complex.normSq (vertical p v)=_
  field_simp [hm,hw]; ring

theorem variation_smooth {t : ℝ} (ht : 0<t) : ContDiff ℝ (⊤ : ℕ∞) (fun w : C2 × C2 => variation t w.1 w.2) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) fibreSquare := by unfold fibreSquare; fun_prop
  have den : ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => t^2+fibreSquare p) := contDiff_const.add hf
  have hm : ContDiff ℝ (⊤ : ℕ∞) (momentum t) := den.sqrt (fun p => (denom_pos ht p).ne')
  have hr : ContDiff ℝ (⊤ : ℕ∞) (variationRate t) := contDiff_const.div den (fun p => (denom_pos ht p).ne')
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun w : C2 × C2 => vertical w.1 w.2) := by
    have conj : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
    unfold vertical coefficient; simp only [complex_weight]; fun_prop
  unfold variation
  apply ContDiff.mul (hr.comp contDiff_fst)
  apply ContDiff.sub
  · apply ContDiff.mul
    · exact (hm.comp contDiff_fst).div ((weight_smooth.comp (contDiff_fst.comp contDiff_fst)).pow 2)
        (fun q => pow_ne_zero _ (CapMetric.weight_pos _).ne')
    · exact normSq_smooth.comp (contDiff_fst.comp contDiff_snd)
  · apply ContDiff.mul
    · exact contDiff_const.div (contDiff_const.mul (hm.comp contDiff_fst)) (fun q => mul_ne_zero (by norm_num) (momentum_pos ht _).ne')
    · exact normSq_smooth.comp hv

theorem chart_change {t : ℝ} (ht : 0<t) {p : C2} (hp : p.1≠0) (v : C2) :
    variation t (affineChange p) (fderiv ℂ affineChange p v)=variation t p v := by
  have equ (u : ℝ) : metricSquare u (affineChange p) (fderiv ℂ affineChange p v)=metricSquare u p v := by
    unfold metricSquare momentum; rw [EHMaximum.fibreSquare_change hp,energy_change _ _ hp]
  exact (parameter_derivative ht _ _).unique ((parameter_derivative ht p v).congr_of_eventuallyEq
    (Eventually.of_forall equ))

theorem radial_match {a r : ℝ} (p : C2) (hr : r^4=a^4+fibreSquare p) :
    variationRate (a^2) p=EguchiHanson.AngularForms.modeAmplitude a r := by
  unfold variationRate EguchiHanson.AngularForms.modeAmplitude; rw [hr]; ring_nf

theorem relative_bound {t : ℝ} (ht : 0<t) (p v : C2) :
    |variation t p v|≤variationRate t p*metricSquare t p v := by
  let m := momentum t p
  have hm : 0<m := momentum_pos ht p
  have ra : 0≤variationRate t p := div_nonneg ht.le (denom_pos ht p).le
  rw [variation,abs_mul,abs_of_nonneg ra]
  apply mul_le_mul_of_nonneg_left _ ra
  change |m/(CapMetric.weight p.1)^2*Complex.normSq v.1-1/(4*m)*Complex.normSq (vertical p v)|≤
    m/(CapMetric.weight p.1)^2*Complex.normSq v.1+1/(4*m)*Complex.normSq (vertical p v)
  have b₁ := mul_nonneg (div_nonneg hm.le (sq_nonneg (CapMetric.weight p.1))) (Complex.normSq_nonneg v.1)
  have b₂ := mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num : (0:ℝ)≤4) hm.le)) (Complex.normSq_nonneg (vertical p v))
  exact abs_le.mpr ⟨by linarith only [b₁],by linarith only [b₂]⟩

theorem horizontal_eigenvalue (t : ℝ) (p : C2) :
    variation t p (EHMaximum.horizontal p)=variationRate t p*metricSquare t p (EHMaximum.horizontal p) := by
  simp [variation,metricSquare,energy,EHMaximum.vertical_horizontal]

theorem fibre_eigenvalue (t : ℝ) (p : C2) :
    variation t p EHMaximum.alongFibre= -(variationRate t p)*metricSquare t p EHMaximum.alongFibre := by
  simp [variation,metricSquare,energy,EHMaximum.alongFibre]

theorem bolt_value {t : ℝ} (ht : 0<t) (s v : ℂ) :
    variation t (s,0) (v,0)=Complex.normSq v/(CapMetric.weight s)^2 := by
  have m : momentum t (s,0)=t := by simp [momentum,fibreSquare,Real.sqrt_sq ht.le]
  simp [variation,variationRate,m,fibreSquare,vertical,coefficient]
  field_simp [ht.ne',(CapMetric.weight_pos s).ne']

theorem bolt_period {t : ℝ} (ht : 0<t) : (∫ s : ℂ, variation t (s,0) (1,0))=Real.pi := by
  simp_rw [bolt_value ht]
  simpa only [Complex.normSq_one,one_pow,mul_one] using exceptional_chart_area 1

end Ricci5.Kummer.EHBolt
