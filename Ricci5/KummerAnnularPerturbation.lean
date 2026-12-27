import Ricci5.KummerAnnularInverse
import Ricci5.KummerCompactPerturbation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Factor the difference of the inverse matrices and the real principal
coefficients by (a/r)^4. The remaining profile is smooth through t=0 on
a normalized shell where the volume density stays positive. -/
noncomputable section
namespace Ricci5.Kummer.Annular
open CanonicalForm CapMetric HodgeAffine Wirtinger Schauder

def flat (i j : Fin 2) : ℂ := if i=j then 1/2 else 0

def errorWeights (t s b : ℝ) (l : Fin 2) : ℝ :=
  if l=0 then -increment t s b/(2*b*momentumN t s b)
  else (increment t s b-b*densitySlope s b)/(2*densityN t s b*b^2)

def inverseProfile (t s : ℝ) (z : C2) := gram (errorWeights t s (flatNorm z)) (basis z)

theorem inverse_expansion {t s : ℝ} {z : C2} (ht : 0≤t) (hb : 0<flatNorm z)
    (hD : densityN t s (flatNorm z)≠0) (i j : Fin 2) :
    halfInverse (momentumN t s (flatNorm z)) (densityN t s (flatNorm z)) z i j=
      flat i j+(t:ℂ)*inverseProfile t s z i j := by
  let b:=flatNorm z
  let Q:=momentumN t s b
  let D:=densityN t s b
  let u:=increment t s b
  let e:=densitySlope s b
  have hq : 0<Q := momentum_posN ht hb s
  have he : Q-b=t*u := momentum_error ht hb s
  have hdr : Q-D*b=t*(u-b*e) := by change Q-(1+t*e)*b=_; linear_combination he
  have hw (l : Fin 2) : weights Q D b l=weights b 1 b l+t*errorWeights t s b l := by
    fin_cases l
    · change 1/(2*Q)=1/(2*b)+t*(-u/(2*b*Q))
      have hb' : b≠0 := hb.ne'
      field_simp [hb',hq.ne']
      linarith only [he]
    · change Q/(2*D*b^2)=b/(2*1*b^2)+t*((u-b*e)/(2*D*b^2))
      have hd : D≠0 := hD
      have hb' : b≠0 := hb.ne'
      field_simp [hb',hd]
      linear_combination hdr
  rw [show flat i j=halfInverse b 1 z i j from (inverse_flat hb i j).symm]
  change gram (weights Q D b) (basis z) i j=gram (weights b 1 b) (basis z) i j+
    (t:ℂ)*gram (errorWeights t s b) (basis z) i j
  simp only [gram,hw,Complex.ofReal_add,Complex.ofReal_mul,Fin.sum_univ_two]
  ring

def stretch (i : Fin 2) : ℝ := if i=0 then 1 else 2
def chartMatrix (H : Fin 2 → Fin 2 → ℂ) (i j : Fin 2) := ((stretch i*stretch j:ℝ):ℂ)*H i j
def reference : Fin 2 → Fin 2 → ℂ := ![![(1:ℂ)/2,0],![0,2]]

theorem chart_flat : chartMatrix flat=reference := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [chartMatrix,flat,stretch,reference]

private theorem affine_principal (u : ℝ) (H A : Fin 2 → Fin 2 → ℂ) (k j i : I) :
    ComplexChart.principal (fun m b => H m b+(u:ℂ)*A m b) k j i=
    (1-u)*ComplexChart.principal H k j i+u*ComplexChart.principal (fun m b => H m b+A m b) k j i := by
  have eqn (m b : Fin 2) :
      ComplexChart.difference (fun k l => H k l+(u:ℂ)*A k l) m b=
      ((1-u:ℝ):ℂ)*ComplexChart.difference H m b+
        (u:ℂ)*ComplexChart.difference (fun k l => H k l+A k l) m b := by
    simp only [ComplexChart.difference,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  unfold ComplexChart.principal
  dsimp only
  simp only [eqn,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  split_ifs <;> ring

def realProfile (t s : ℝ) (z : C2) (k j i : I) := ComplexChart.principal
  (fun m b => reference m b+chartMatrix (inverseProfile t s z) m b) k j i

theorem principal_expansion {t s : ℝ} {z : C2} (ht : 0≤t) (hb : 0<flatNorm z)
    (hD : densityN t s (flatNorm z)≠0) (k j i : I) :
    ComplexChart.principal (chartMatrix (halfInverse (momentumN t s (flatNorm z)) (densityN t s (flatNorm z)) z)) k j i=
      t*realProfile t s z k j i := by
  have e : chartMatrix (halfInverse (momentumN t s (flatNorm z)) (densityN t s (flatNorm z)) z)=
      fun m b => reference m b+(t:ℂ)*chartMatrix (inverseProfile t s z) m b := by
    funext m b
    rw [←chart_flat,chartMatrix, inverse_expansion ht hb hD]
    change _=((stretch m*stretch b:ℝ):ℂ)*flat m b+(t:ℂ)*(((stretch m*stretch b:ℝ):ℂ)*_)
    ring
  rw [e,affine_principal,ComplexChart.principal_zero _ (show reference=![![(1:ℂ)/2,0],![0,2]] from rfl)]
  simp [realProfile]

abbrev Parameters := ℝ × ℝ × C2

private theorem smooth_entry (i j : Fin 2) {v : Parameters}
    (ht : 0≤v.1) (hb : 0<flatNorm v.2.2) (hD : densityN v.1 v.2.1 (flatNorm v.2.2)≠0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Parameters => inverseProfile w.1 w.2.1 w.2.2 i j) v := by
  let b (w : Parameters) := flatNorm w.2.2
  have hs : ContDiff ℝ (⊤ : ℕ∞) b := by unfold b flatNorm; fun_prop
  have hq := (momentum_smoothAt (z:=(v.1,v.2.1,b v)) ht hb).comp v
    (contDiffAt_fst.prodMk ((contDiffAt_fst.comp v contDiffAt_snd).prodMk hs.contDiffAt))
  have he := (slope_smoothAt (z:=(v.2.1,b v)) hb).comp v
    ((contDiffAt_fst.comp v contDiffAt_snd).prodMk hs.contDiffAt)
  have hc := Radial.cutoff_smooth
  have hu : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Parameters => increment w.1 w.2.1 (b w)) v :=
    (hc.contDiffAt.comp v ((contDiffAt_fst.comp v contDiffAt_snd).mul hs.contDiffAt)).div
      (hq.add hs.contDiffAt) (add_pos (momentum_posN ht hb _) hb).ne'
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Parameters => densityN w.1 w.2.1 (b w)) v :=
    contDiffAt_const.add (contDiffAt_fst.mul he)
  have hw (l : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Parameters => (errorWeights w.1 w.2.1 (b w) l:ℂ)) v := by
    apply Complex.ofRealCLM.contDiff.contDiffAt.comp v
    fin_cases l
    · exact hu.neg.div ((contDiffAt_const.mul hs.contDiffAt).mul hq)
        (mul_ne_zero (mul_ne_zero (by norm_num) hb.ne') (momentum_posN ht hb _).ne')
    · exact (hu.sub (hs.contDiffAt.mul he)).div ((contDiffAt_const.mul hd).mul (hs.contDiffAt.pow 2))
        (mul_ne_zero (mul_ne_zero (by norm_num) hD) (pow_ne_zero 2 hb.ne'))
  have cj : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have vec (l m : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun w : Parameters => component (basis w.2.2 l) m) := by
    fin_cases l <;> fin_cases m
    · exact (cj.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).neg
    · exact cj.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    · exact contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    · exact contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have term (l : Fin 2) := ((hw l).mul (vec l i).contDiffAt).mul (cj.contDiffAt.comp v (vec l j).contDiffAt)
  simpa only [inverseProfile,gram,Fin.sum_univ_two,b,Function.comp_def,Pi.add_def,Pi.mul_def] using (term 0).add (term 1)

theorem profile_smooth (k j i : I) {v : Parameters}
    (ht : 0≤v.1) (hb : 0<flatNorm v.2.2) (hD : densityN v.1 v.2.1 (flatNorm v.2.2)≠0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Parameters => realProfile w.1 w.2.1 w.2.2 k j i) v := by
  have H : ContDiff ℝ (⊤ : ℕ∞) (fun A : Fin 2 → Fin 2 → ℂ => ComplexChart.principal A k j i) :=
    principal_comp_smooth (H:=id) (fun m b => by dsimp; fun_prop) k j i
  apply H.contDiffAt.comp v
  apply contDiffAt_pi.mpr
  intro m
  apply contDiffAt_pi.mpr
  intro b
  exact contDiffAt_const.add (contDiffAt_const.mul (smooth_entry m b ht hb hD))

end Ricci5.Kummer.Annular
