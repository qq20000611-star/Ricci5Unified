import Ricci5.KummerScalarChartInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In complex dimension two the complete Monge–Ampère difference is a
divergence. The second-order remainder has an explicit flux quadratic in a
potential and its derivatives. These identities use the actual Kähler
potential throughout the resolution charts. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger

def hessianFlux (f g : Scalar) := raise (cofactor (hessianEntry f)) (holGradient g)

theorem hessianFlux_div (f g : Scalar) :
    barDiv (hessianFlux f g)=
      hessianEntry f 1 1*hessianEntry g 0 0-hessianEntry f 0 1*hessianEntry g 1 0-
      hessianEntry f 1 0*hessianEntry g 0 1+hessianEntry f 0 0*hessianEntry g 1 1 := by
  have closed : cofactorClosed 1 (cofactor (hessianEntry f)) := by
    intro i; simpa using hessian_cofactor_div f i
  have flux := cofactor_flux closed (holGradient g)
  have one : multiplyVec 1 (hessianFlux f g)=hessianFlux f g := by
    funext i; exact one_mul _
  change barDiv (multiplyVec 1 (hessianFlux f g))=_ at flux
  rw [one,one_mul] at flux
  rw [flux]
  simp only [gauge,Fin.sum_univ_two,cofactor,Matrix.cons_val_zero,Matrix.cons_val_one,
    holGradient,hessianEntry]
  ring

theorem hessianFlux_div_self (f : Scalar) :
    barDiv (hessianFlux f f)=2*det (hessianEntry f) := by
  rw [hessianFlux_div,det]; ring

theorem mongeAmpere_difference (f g : Scalar) :
    2*(det (hessianEntry f)-det (hessianEntry g))=barDiv (hessianFlux (f+g) (f-g)) := by
  rw [hessianFlux_div]
  simp only [det,hessianEntry,Z,B,W_add,W_sub]
  ring

theorem mongeAmpere_remainder (f g : Scalar) :
    2*(det (hessianEntry (f+g))-det (hessianEntry f)-barDiv (hessianFlux f g))=
      barDiv (hessianFlux g g) := by
  rw [hessianFlux_div_self,hessianFlux_div]
  simp only [det,hessianEntry,B,Z,W_add]
  ring

theorem chart_linear_flux (P : BackgroundScale) (i : ChartIndex) (f : Scalar) :
    hessianFlux (potentialField P i) f=
      multiplyVec (C 2*chartDensity P i) (raise (chartInverse P i) (holGradient f)) := by
  funext j
  simp only [hessianFlux,raise,multiplyVec,Fin.sum_univ_two]
  have row (k : Fin 2) : C 2*chartDensity P i*chartInverse P i k j=
      cofactor (hessianEntry (potentialField P i)) k j := by
    rw [mul_assoc,density_times_inverse,←mul_assoc]
    have e : C 2*C (1/2)=1 := by apply ext; intro p; norm_num
    rw [e,one_mul]
  rw [mul_add,←mul_assoc,←mul_assoc,row,row]

/-- The background inverse in the linear term is the inverse of the actual
chart metric. The remaining flux vanishes to second order at zero. -/
theorem chart_mongeAmpere (P : BackgroundScale) (i : ChartIndex) (f : Scalar) :
    2*(det (hessianEntry (potentialField P i+f))-chartDensity P i-
        barDiv (multiplyVec (C 2*chartDensity P i) (raise (chartInverse P i) (holGradient f))))=
      barDiv (hessianFlux f f) := by
  rw [←chart_linear_flux]
  exact mongeAmpere_remainder (potentialField P i) f

end Ricci5.Kummer.Wirtinger
