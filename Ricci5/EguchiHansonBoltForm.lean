import Ricci5.EguchiHansonBoltVariation
import Ricci5.KummerClosedKahlerForm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth local potential for the closed primitive period form on O(-2).
Its Levi form equals the actual area derivative of the metric. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric CapMetric.LineJet Forms

private def rad (t x : ℝ) := Real.sqrt (t^2+x)
private def profile (t x : ℝ) := -Real.log (t+rad t x)
private def slope (t x : ℝ) := -1/(2*rad t x*(t+rad t x))

def potential (t : ℝ) (p : C2) := Real.log (CapMetric.weight p.1)+profile t (fibreSquare p)

private theorem dRad {t x : ℝ} (h : 0<t^2+x) :
    HasDerivAt (rad t) (1/(2*rad t x)) x := by
  change HasDerivAt (fun y => Real.sqrt (t^2+y)) (1/(2*Real.sqrt (t^2+x))) x
  simpa only [id_eq,one_div] using (((hasDerivAt_id x).const_add (t^2)).sqrt h.ne')

private theorem dProfile {t x : ℝ} (ht : 0<t) (h : 0<t^2+x) :
    HasDerivAt (profile t) (slope t x) x := by
  have q : 0<rad t x := Real.sqrt_pos.mpr h
  have hj := (((dRad h).const_add t).log (add_pos ht q).ne').neg
  apply hj.congr_deriv
  unfold slope; field_simp [q.ne',(add_pos ht q).ne']

private theorem profile_jet {t x : ℝ} (ht : 0<t) (hx : 0≤x) :
    HasJet (profile t) x (slope t x) ((t+2*rad t x)/(4*(rad t x)^3*(t+rad t x)^2)) := by
  have h : 0<t^2+x := add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) hx
  have q : 0<rad t x := Real.sqrt_pos.mpr h
  have near : ∀ᶠ u in 𝓝 x, 0<t^2+u := (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds h
  refine ⟨slope t,near.mono (fun _ z => dProfile ht z),rfl,?_⟩
  have p := dRad h
  have hd := (p.const_mul 2).mul (p.const_add t)
  have nn : 2*rad t x*(t+rad t x)≠0 := ne_of_gt (mul_pos (mul_pos (by norm_num) q) (add_pos ht q))
  apply ((hasDerivAt_const x (-1:ℝ)).div hd nn).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [q.ne',(add_pos ht q).ne']; ring

theorem potential_smooth {t : ℝ} (ht : 0<t) : ContDiff ℝ (⊤ : ℕ∞) (potential t) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) fibreSquare := by unfold fibreSquare; fun_prop
  have hm : ContDiff ℝ (⊤ : ℕ∞) (momentum t) :=
    (contDiff_const.add hf).sqrt (fun p => (add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (fibreSquare_nonneg p)).ne')
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => Real.log (CapMetric.weight p.1)+ -Real.log (t+momentum t p))
  exact ((weight_smooth.comp contDiff_fst).log (fun p => (CapMetric.weight_pos p.1).ne')).add
    ((contDiff_const.add hm).log (fun p => (add_pos ht (momentum_pos ht p)).ne')).neg

theorem potential_levi {t : ℝ} (ht : 0<t) (p v : C2) :
    lineLevi (potential t) p v=variation t p v := by
  let q := momentum t p
  let W := CapMetric.weight p.1
  have hp : 0<q := momentum_pos ht p
  have hw : 0<W := CapMetric.weight_pos _
  have relation : fibreSquare p=q^2-t^2 := by linarith only [momentum_sq (t:=t) p]
  have kv : Complex.normSq p.2=fibreSquare p/W^2 := by
    dsimp [W,fibreSquare]; field_simp [(CapMetric.weight_pos p.1).ne']
  change lineLevi (fun z : C2 => Real.log (CapMetric.weight z.1)+profile t (fibreSquare z)) p v=variation t p v
  rw [logWeight_profile_levi p v (profile_jet ht (fibreSquare_nonneg p))]
  change Complex.normSq v.1/W^2+(((t+2*q)/(4*q^3*(t+q)^2))*fibreSquare p+
    (-1/(2*q*(t+q))))*Complex.normSq (vertical p v)+2*(-1/(2*q*(t+q)))*
    Complex.normSq p.2*Complex.normSq v.1=(t/(t^2+fibreSquare p))*
    (q/W^2*Complex.normSq v.1-1/(4*q)*Complex.normSq (vertical p v))
  rw [kv,relation,show t^2+(q^2-t^2)=q^2 by ring]
  field_simp [hp.ne',hw.ne',(add_pos ht hp).ne']; ring

def periodForm (t : ℝ) := dOne (dc (potential t))

theorem periodForm_closed {t : ℝ} (ht : 0<t) : extDeriv (periodForm t)=0 :=
  funext fun _ => dOne_closed (dc_smooth (potential_smooth ht)).contDiffAt

theorem periodForm_pair {t : ℝ} (ht : 0<t) (p u v : C2) :
    periodForm t p ![u,v]=(variation t p (u-Complex.I • v)-variation t p (u+Complex.I • v))/4 := by
  rw [periodForm,ddc_polarization (potential_smooth ht),potential_levi ht,potential_levi ht]

theorem periodForm_overlap {t : ℝ} (ht : 0<t) {p : C2} (hp : p.1≠0) (u v : C2) :
    periodForm t (affineChange p) ![fderiv ℂ affineChange p u,fderiv ℂ affineChange p v]=
      periodForm t p ![u,v] := by
  simp only [periodForm_pair ht,←map_smul,←map_sub,←map_add,chart_change ht hp]

theorem periodForm_bolt {t : ℝ} (ht : 0<t) (s : ℂ) :
    periodForm t (s,0) ![((1,0):C2),((Complex.I,0):C2)]=1/(CapMetric.weight s)^2 := by
  rw [periodForm_pair ht]
  change (variation t (s,0) (1-Complex.I*Complex.I,0-Complex.I*0)-
    variation t (s,0) (1+Complex.I*Complex.I,0+Complex.I*0))/4=_
  simp only [Complex.I_mul_I,mul_zero,sub_zero,add_zero,bolt_value ht]
  norm_num [Complex.normSq_apply]; ring

theorem periodForm_period {t : ℝ} (ht : 0<t) :
    (∫ s : ℂ, periodForm t (s,0) ![((1,0):C2),((Complex.I,0):C2)])=Real.pi := by
  simp_rw [periodForm_bolt ht]
  simpa only [one_pow,mul_one] using exceptional_chart_area 1

theorem periodForm_primitive {t : ℝ} (ht : 0<t) (p : C2) :
    lineLevi (potential t) p (EHMaximum.horizontal p)/metricSquare t p (EHMaximum.horizontal p)+
    lineLevi (potential t) p EHMaximum.alongFibre/metricSquare t p EHMaximum.alongFibre=0 := by
  have q := momentum_pos ht p
  have wh := CapMetric.weight_pos p.1
  have b₁ : 0<metricSquare t p (EHMaximum.horizontal p) := by
    simp only [metricSquare,energy,EHMaximum.vertical_horizontal,Complex.normSq_zero,mul_zero,add_zero]
    change 0<momentum t p/(CapMetric.weight p.1)^2*Complex.normSq 1
    rw [Complex.normSq_one,mul_one]; positivity
  have b₂ : 0<metricSquare t p EHMaximum.alongFibre := by
    simp only [metricSquare,energy,EHMaximum.vertical_fibre,Complex.normSq_ofReal]
    change 0<momentum t p/(CapMetric.weight p.1)^2*Complex.normSq 0+1/(4*momentum t p)*(CapMetric.weight p.1*CapMetric.weight p.1)
    rw [Complex.normSq_zero,mul_zero,zero_add]; positivity
  rw [potential_levi ht,potential_levi ht,horizontal_eigenvalue,fibre_eigenvalue]
  field_simp [b₁.ne',b₂.ne'] <;> ring

end Ricci5.Kummer.EHBolt
