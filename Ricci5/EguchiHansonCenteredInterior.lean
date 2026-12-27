import Ricci5.EguchiHansonCenteredFrame
import Ricci5.KummerCompactFreezing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Interior estimates with one radius and constant for every center in a
compact set of either unit Eguchi–Hanson chart. Coordinates and one-forms
are both transformed with the frame frozen at the center. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.CenteredCap
open CanonicalForm Wirtinger ChartCompactness HodgeAffine EHMaximum Schauder

theorem gain_smooth : ContDiff ℝ (⊤ : ℕ∞) gain := by
  have hq : ContDiff ℝ (⊤ : ℕ∞) (Q 1) :=
    (contDiff_const.add ((CapMetric.normSq_smooth.comp contDiff_snd).mul
      ((CapMetric.weight_smooth.comp contDiff_fst).pow 2))).sqrt
      (fun p => (add_pos_of_pos_of_nonneg (pow_pos (by norm_num : (0:ℝ)<1) 4) (CapMetric.fibreSquare_nonneg p)).ne')
  exact (CapMetric.weight_smooth.comp contDiff_fst).div (hq.sqrt (fun p => (Q_pos (by norm_num) p).ne'))
    (fun p => (Real.sqrt_pos.mpr (Q_pos (by norm_num) p)).ne')

theorem tilt_smooth : ContDiff ℝ (⊤ : ℕ∞) tilt := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => (CapMetric.weight p.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (CapMetric.weight_smooth.comp contDiff_fst)
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => -(2*p.2*star p.1)/(CapMetric.weight p.1:ℂ))
  have hn : ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => -(2*p.2*star p.1)) :=
    ((contDiff_const.mul contDiff_snd).mul (hc.comp contDiff_fst)).neg
  simpa only [div_eq_mul_inv,Function.comp_def,Pi.inv_def,Pi.mul_def] using hn.mul (hd.inv (fun (p : C2) =>
    Complex.ofReal_ne_zero.mpr (CapMetric.weight_pos p.1).ne'))

private theorem complexGain_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => (gain p:ℂ)) :=
  Complex.ofRealCLM.contDiff.comp gain_smooth

private theorem reciprocal_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => (gain p:ℂ)⁻¹) :=
  complexGain_smooth.inv (fun p => by exact_mod_cast (gain_pos p).ne')

theorem point_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => point z.1 z.2) := by
  have hg := complexGain_smooth.comp (contDiff_fst (F:=C2))
  have hi := reciprocal_smooth.comp (contDiff_fst (F:=C2))
  have ht := tilt_smooth.comp (contDiff_fst (F:=C2))
  have u := (contDiff_fst (𝕜:=ℝ) (E:=ℂ) (F:=ℂ) (n:=(⊤ : ℕ∞))).comp (contDiff_snd (E:=C2))
  have v := (contDiff_snd (𝕜:=ℝ) (E:=ℂ) (F:=ℂ) (n:=(⊤ : ℕ∞))).comp (contDiff_snd (E:=C2))
  exact contDiff_fst.add ((hg.mul u).prodMk (((ht.mul hg).mul u).add (hi.mul v)))

private theorem back_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => back z.1 z.2) := by
  have hg := complexGain_smooth.comp (contDiff_fst (F:=C2))
  have hi := reciprocal_smooth.comp (contDiff_fst (F:=C2))
  have ht := tilt_smooth.comp (contDiff_fst (F:=C2))
  have u := (contDiff_fst (𝕜:=ℝ) (E:=ℂ) (F:=ℂ) (n:=(⊤ : ℕ∞))).comp (contDiff_snd (E:=C2))
  have v := (contDiff_snd (𝕜:=ℝ) (E:=ℂ) (F:=ℂ) (n:=(⊤ : ℕ∞))).comp (contDiff_snd (E:=C2))
  exact (hi.mul u).prodMk (hg.mul (v.sub (ht.mul u)))

private theorem rel_smooth (l i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => component (relativeFrame z.1 z.2 l) i) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => frame p l) := by
    fin_cases l
    · exact contDiff_const.prodMk tilt_smooth
    · exact contDiff_const
  have H := back_smooth.comp ((contDiff_fst (F:=C2)).prodMk (hf.comp contDiff_snd))
  fin_cases i
  · exact contDiff_fst.comp H
  · exact contDiff_snd.comp H

private theorem mu_smooth (l : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => (frameWeight 1 z.2 l:ℂ)) := by
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => frameWeight 1 z.2 l) := by
    fin_cases l
    · change ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => frameWeight 1 z.2 0)
      simp_rw [(weights _).1]
      exact ((gain_smooth.comp contDiff_snd).pow 2).div_const 2
    · change ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => frameWeight 1 z.2 1)
      simp_rw [(weights _).2]
      exact contDiff_const.div ((gain_smooth.comp contDiff_snd).pow 2)
        (fun z => pow_ne_zero 2 (gain_pos z.2).ne')
  exact Complex.ofRealCLM.contDiff.comp hr

theorem inverse_smooth (i b : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => pulledInverse z.1 z.2 i b) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have term (l : Fin 2) := ((mu_smooth l).mul (rel_smooth l i)).mul (hs.comp (rel_smooth l b))
  simpa only [pulledInverse,gram,Fin.sum_univ_two,Function.comp_def,Pi.add_def,Pi.mul_def] using (term 0).add (term 1)

def location (p : C2) (x : E) := point p (ComplexChart.physical x)
def centeredCoeff (p : C2) : Coefficients := fun k j i x =>
  ComplexChart.principal (pulledInverse p (location p x)) k j i

theorem location_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × E => location z.1 z.2) :=
  point_smooth.comp (contDiff_fst.prodMk (ComplexChart.physical.contDiff.comp contDiff_snd))

theorem coeff_smooth (k j i : I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × E => centeredCoeff z.1 k j i z.2) :=
  principal_comp_smooth (fun m b => (inverse_smooth m b).comp (contDiff_fst.prodMk location_smooth)) k j i

theorem coeff_zero (p : C2) (k j i : I) : centeredCoeff p k j i 0=0 := by
  simp only [centeredCoeff,location,map_zero,point_at_zero]
  exact ComplexChart.principal_zero _ (normalized_center p) k j i

def unitRows (p : C2) (w : C2 → C2) (k : I) (x : E) : ℝ :=
  let y := location p x
  ComplexChart.realOutput (hodgeRows (fun i b => (Bolt.unitInverse i b).val y) (fderiv ℝ w y)) k

theorem rows_eq {p : C2} {w : C2 → C2} {x : E} (hw : DifferentiableAt ℝ w (location p x)) (k : I) :
    chartVariableRows (centeredCoeff p) (ComplexChart.realForm (pullForm p w)) k x=unitRows p w k x := by
  have hd : DifferentiableAt ℝ w (point p (ComplexChart.physical x)) := hw
  have d : DifferentiableAt ℝ (pullForm p w) (ComplexChart.physical x) :=
    ((adapted p).dual.restrictScalars ℝ).differentiableAt.comp (ComplexChart.physical x)
      (hd.comp (ComplexChart.physical x) (point_derivative p _).differentiableAt)
  have e := ComplexChart.coordinate_rows_eq (pullForm p w) x d (pulledInverse p (location p x)) k
  rw [pull_derivative hw,rows_centered] at e
  exact e

theorem pullForm_smoothOn {Ω : Set C2} {w : C2 → C2} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w Ω) (p : C2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pullForm p w) (point p ⁻¹' Ω) :=
  ((adapted p).dual.restrictScalars ℝ).contDiff.comp_contDiffOn
    (hw.comp (contDiff_const.add ((adapted p).tangent.restrictScalars ℝ).contDiff).contDiffOn (fun _ hx => hx))

theorem compact_interior {K : Set C2} (hK : IsCompact K) {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ p∈K, ∀ (Ω : Set C2) (w : C2 → C2) {R U J : ℝ},
      0<R → R≤r → 0≤U → 0≤J → IsOpen Ω → (∀ x∈closedBall 0 R, location p x∈Ω) →
      ContDiffOn ℝ (⊤ : ℕ∞) w Ω →
      (∀ j x, x∈closedBall 0 R → |ComplexChart.realForm (pullForm p w) j x|≤U) →
      (∀ k, HolderOn (unitRows p w k) (closedBall 0 R) α J) →
      ∀ j i, ScaledBounds (chartGrad (ComplexChart.realForm (pullForm p w)) j i)
        (closedBall 0 (R/2)) R α (C*(U+R^(1+α)*J)) := by
  obtain ⟨r,C,hr,hC,est⟩ := compact_frozen_interior hK centeredCoeff coeff_smooth (fun p _ => coeff_zero p) ha ha'
  refine ⟨r,C,hr,hC,?_⟩
  intro p hp Ω w R U J hR hfit hU hJ ho inc hw hu hj
  apply est p hp (location p ⁻¹' Ω) _ hR hfit hU hJ
    (ho.preimage (location_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous)
    (fun x hx => inc x hx) (ComplexChart.realForm_smoothOn (pullForm_smoothOn hw p)) hu
  intro k x hx y hy
  have diff (z : E) (hz : z∈closedBall 0 R) : DifferentiableAt ℝ w (location p z) :=
    ((hw _ (inc z hz)).contDiffAt (ho.mem_nhds (inc z hz))).differentiableAt (by simp)
  rw [rows_eq (diff x hx),rows_eq (diff y hy)]
  exact hj k x hx y hy

end Ricci5.Kummer.CenteredCap
