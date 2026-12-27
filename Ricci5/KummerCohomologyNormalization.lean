import Ricci5.KummerGlobalVolume
import Ricci5.KummerNormalizedWedge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The constant change of basis determined by the integrated wedge matrix
of sixteen equally marked caps. The calculation uses the probability
measure pushed forward from the four-torus. -/
noncomputable section
open Matrix MeasureTheory
namespace Ricci5.Kummer.Forms.Gram
open PeriodFrame CapVolume

theorem raw_one (p : Period) : raw 1 p=1 := by
  ext i j
  simp [raw,Matrix.one_apply]

theorem raw_transpose (d : ℝ) (p : Period) : (raw d p).transpose=raw d p := by
  ext i j
  simp only [Matrix.transpose_apply,raw]
  by_cases h : i=j
  · subst j; rfl
  · simp only [if_neg h,if_neg (Ne.symm h)]; ring

private def axisMatrix (p : Period) : TripleMatrix := fun i j => unitCoord p i*unitCoord p j

private theorem axis_sq {p : Period} (hp : 0<magnitude p) : axisMatrix p*axisMatrix p=axisMatrix p := by
  ext i j
  simp only [Matrix.mul_apply,axisMatrix,Fin.sum_univ_three]
  linear_combination unitCoord p i * unitCoord p j * unit_sq hp

private theorem raw_axis (d : ℝ) (p : Period) : raw d p=1+(d-1) • axisMatrix p := by
  ext i j
  simp only [raw,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,axisMatrix]
  ring

theorem raw_mul (d e : ℝ) {p : Period} (hp : 0<magnitude p) :
    raw d p*raw e p=raw (d*e) p := by
  simp only [raw_axis,Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,Matrix.smul_mul,
    Matrix.mul_smul,axis_sq hp]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- The entries use the same radial density as the marked cap wedge formula. -/
theorem raw_integral (P : BackgroundScale) (p : Period) (i j : Fin 3) :
    (∫ y, raw (P.relativeDensity y) p i j ∂flatMeasure)=raw (mean P) p i j := by
  have h : Integrable (fun y => P.relativeDensity y-1) flatMeasure := (density_integrable P).sub (integrable_const (1:ℝ))
  simp only [raw]
  rw [integral_add (integrable_const (if i=j then (1:ℝ) else 0)) ((h.mul_const (unitCoord p i)).mul_const (unitCoord p j)),
    integral_mul_const,integral_mul_const,integrated_volume_defect,integral_const]
  simp [mean]

def basisChange (P : BackgroundScale) (p : Period) : TripleMatrix :=
  raw (Real.sqrt (mean P))⁻¹ p

theorem basisChange_congruence (P : BackgroundScale) {p : Period} (hp : 0<magnitude p) (d : ℝ) :
    basisChange P p*raw d p*(basisChange P p).transpose=raw (d/mean P) p := by
  simp only [basisChange,raw_transpose,raw_mul _ _ hp]
  congr 1
  have h := Real.sq_sqrt (mean_pos P).le
  have h₁ := (Real.sqrt_pos.mpr (mean_pos P)).ne'
  field_simp [h₁,(mean_pos P).ne']
  linear_combination -d*h

theorem basisChange_normalizes (P : BackgroundScale) {p : Period} (hp : 0<magnitude p) :
    basisChange P p*raw (mean P) p*(basisChange P p).transpose=1 := by
  rw [basisChange_congruence P hp,div_self (mean_pos P).ne',raw_one]

/-- Entrywise mean after the *same* constant change of basis at every point. -/
theorem changed_wedge_integral (P : BackgroundScale) {p : Period} (hp : 0<magnitude p) (i j : Fin 3) :
    (∫ y, (basisChange P p*raw (P.relativeDensity y) p*(basisChange P p).transpose) i j ∂flatMeasure)
      =(1 : TripleMatrix) i j := by
  simp_rw [basisChange_congruence P hp,raw]
  have h : Integrable (fun y => P.relativeDensity y/mean P-1) flatMeasure := ((density_integrable P).div_const (mean P)).sub (integrable_const (1:ℝ))
  rw [integral_add (integrable_const (if i=j then (1:ℝ) else 0)) ((h.mul_const (unitCoord p i)).mul_const (unitCoord p j)),integral_mul_const,
    integral_mul_const,integral_sub ((density_integrable P).div_const _) (integrable_const _),
    integral_div,integral_density,div_self (mean_pos P).ne']
  simp [Matrix.one_apply]

theorem changed_cap (M : Marking) {p : Period} (hh : 0<horizontal p) (hM : M.rotation=PeriodFrame.lift p)
    (b : Tip) (s : Bool) (x : CanonicalForm.C2) :
    ∃ A : CanonicalForm.C2 ≃L[ℝ] CanonicalForm.C2,
      basisChange M.scale p*fromCap M b s x A*(basisChange M.scale p).transpose=
        raw (CapMetric.capD M.scale.a M.scale.S x/mean M.scale) p := by
  have hp : 0<magnitude p := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  obtain ⟨A,h,_,_⟩ := on_marked_cap M hh hM b s x
  exact ⟨A,by rw [h,basisChange_congruence M.scale hp]⟩

end Ricci5.Kummer.Forms.Gram
