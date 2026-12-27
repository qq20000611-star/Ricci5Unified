import Ricci5.EguchiHansonInverse
import Ricci5.KummerHodgeLimitChart
import Ricci5.KummerCapRescaledMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact scaling of the first-order operator on a physical Eguchi–Hanson
cap. Its curl and inverse-metric trace have the same factor a² after pullback
with the line-bundle dilation, including on the exceptional curve. -/
noncomputable section
namespace Ricci5.Kummer.CapHodgeScale
open CanonicalForm CapMetric Wirtinger ChartCompactness EHMaximum

def linear (a : ℝ) : C2 →L[ℝ] C2 :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((a^2) • ContinuousLinearMap.snd ℝ ℂ ℂ)

theorem linear_apply (a : ℝ) (p : C2) : linear a p=CapScale.dilate a p := rfl

def factor (a : ℝ) (i : Fin 2) : ℝ := if i=0 then 1 else a^2

theorem q_dilate {a : ℝ} (ha : 0<a) (p : C2) : Q a (linear a p)=a^2*Q 1 p := by
  apply (sq_eq_sq₀ (Q_pos ha _).le (mul_nonneg (sq_nonneg _) (Q_pos (by norm_num : (0:ℝ)<1) p).le)).mp
  have f (v : C2) : fibreSquare v=(radiusSq v)^2 := (radiusSq_square v).symm
  rw [Q,mul_pow, Q,Real.sq_sqrt (add_nonneg (pow_nonneg ha.le 4) (fibreSquare_nonneg _)),
    Real.sq_sqrt (by linarith [fibreSquare_nonneg p]),f (linear a p),f p,linear_apply,CapScale.dilate_radius]
  ring

theorem inverse_dilate {a : ℝ} (ha : 0<a) (p : C2) (i b : Fin 2) :
    ((factor a i * factor a b : ℝ):ℂ)*(inverse 1 (by norm_num) i b).val p =
    ((a^2:ℝ):ℂ)*(inverse a ha i b).val (linear a p) := by
  have hn : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  have hq : (Q 1 p:ℂ)≠0 := by exact_mod_cast (Q_pos (by norm_num : (0:ℝ)<1) p).ne'
  have hh : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (weight_pos _).ne'
  have entries (t : ℝ) (ht : 0<t) (z : C2) (m n : Fin 2) :
      (EHMaximum.inverse t ht m n).val z =
      let h : ℂ := CapMetric.weight z.1
      let q : ℂ := Q t z
      ![![(1/2)*h*h*q⁻¹,-(h*star z.2*z.1*q⁻¹)],
        ![-(h*z.2*star z.1*q⁻¹),2*(star z.2*z.2*star z.1*z.1*q⁻¹+q*h⁻¹*h⁻¹)]] m n := by
    fin_cases m <;> fin_cases n <;>
      simp [EHMaximum.inverse,hinv,qinv,hfun_val]
  have e₁ : (linear a p).1=p.1 := rfl
  have e₂ : (linear a p).2=((a^2:ℝ):ℂ)*p.2 := by simp [linear_apply,CapScale.dilate,Complex.real_smul]
  have ec : star (((a^2:ℝ):ℂ)*p.2)=((a^2:ℝ):ℂ)*star p.2 := by
    rw [star_mul',Complex.star_def,Complex.conj_ofReal]
  simp only [entries,e₁,e₂,ec,q_dilate ha]
  fin_cases i <;> fin_cases b <;> norm_num [factor] <;> field_simp [hq,hn,hh,ha.ne'] <;> ring_nf <;> simp

private theorem axis_scale (a : ℝ) (i : Fin 2) : linear a (axis i)=factor a i • axis i := by
  fin_cases i <;> simp [axis,linear_apply,CapScale.dilate,factor]

private theorem iaxis_scale (a : ℝ) (i : Fin 2) :
    linear a (Complex.I • axis i)=factor a i • (Complex.I • axis i) := by
  fin_cases i <;> simp [axis,linear_apply,CapScale.dilate,factor]

private theorem component_smul (t : ℝ) (v : C2) (j : Fin 2) :
    component (t • v) j=(t:ℂ)*component v j := by
  fin_cases j <;> simp [component,Complex.real_smul]

private theorem component_scale (a : ℝ) (v : C2) (j : Fin 2) :
    component (linear a v) j=(factor a j:ℂ)*component v j := by
  fin_cases j <;> simp [component,linear_apply,CapScale.dilate,factor,Complex.real_smul]

def pull (a : ℝ) (w : C2 → C2) (p : C2) : C2 := linear a (w (linear a p))

private theorem jet_scale (a : ℝ) (D : C2 →L[ℝ] C2) (s : Bool) (i j : Fin 2) :
    wirtingerJet s i j ((linear a).comp (D.comp (linear a)))=
    ((factor a i * factor a j : ℝ):ℂ)*wirtingerJet s i j D := by
  simp only [wirtingerJet,ContinuousLinearMap.comp_apply,axis_scale,iaxis_scale,
    component_scale,map_smul,component_smul,Complex.ofReal_mul]
  ring

theorem rows_scale {a : ℝ} (ha : 0<a) (p : C2) (D : C2 →L[ℝ] C2) :
    hodgeRows (fun i b => (inverse 1 (by norm_num) i b).val p) ((linear a).comp (D.comp (linear a))) =
    (a^2 : ℝ) • hodgeRows (fun i b => (inverse a ha i b).val (linear a p)) D := by
  apply Prod.ext
  · change wirtingerJet false 0 1 _ - wirtingerJet false 1 0 _ = (a^2 : ℝ) • _
    rw [jet_scale,jet_scale]
    simp [hodgeRows,factor,Complex.real_smul]; ring
  · simp only [hodgeRows,Prod.smul_snd,jet_scale,Complex.real_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro i _
    rw [←mul_assoc,show (inverse 1 (by norm_num) i b).val p * ((factor a b * factor a i : ℝ):ℂ)=
      ((factor a i * factor a b : ℝ):ℂ)*(inverse 1 (by norm_num) i b).val p by rw [mul_comm (factor a b),mul_comm],
      inverse_dilate ha, mul_assoc]

theorem pull_derivative {a : ℝ} {w : C2 → C2} {p : C2} (hw : DifferentiableAt ℝ w (linear a p)) :
    fderiv ℝ (pull a w) p=(linear a).comp ((fderiv ℝ w (linear a p)).comp (linear a)) :=
  ((linear a).hasFDerivAt.comp p (hw.hasFDerivAt.comp p (linear a).hasFDerivAt)).fderiv

theorem pull_smoothOn {Ω : Set C2} {w : C2 → C2} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w Ω) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pull a w) (linear a ⁻¹' Ω) :=
  (linear a).contDiff.comp_contDiffOn (hw.comp (linear a).contDiff.contDiffOn (fun _ hx => hx))

end Ricci5.Kummer.CapHodgeScale
