import Ricci5.KummerScalarMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The two divergence equations for the actual Kähler metric in every Kummer
chart. The density used here is the chart determinant, including the factor
from the holomorphic area form in bolt coordinates. -/
noncomputable section
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm CapMetric MetricRigidity

def chartDensity (P : BackgroundScale) (i : ChartIndex) := det (hessianEntry (potentialField P i))

theorem chartDensity_ne_zero (P : BackgroundScale) (i : ChartIndex) (p : C2) :
    (chartDensity P i).val p≠0 := by
  rw [chartDensity,chart_hessian_det]
  exact Complex.ofReal_ne_zero.mpr (chart_hessian_det_pos P i p).ne'

def inverseDensity (P : BackgroundScale) (i : ChartIndex) : Scalar := pack
  (fun p => ((chartDensity P i).val p)⁻¹)
  ((smooth (chartDensity P i)).inv (chartDensity_ne_zero P i))

def chartInverse (P : BackgroundScale) (i : ChartIndex) : Mat := fun j l =>
  C (1/2)*inverseDensity P i*cofactor (hessianEntry (potentialField P i)) j l

theorem inverse_hermitian (P : BackgroundScale) (i : ChartIndex) (j l : Fin 2) :
    cj (chartInverse P i j l)=chartInverse P i l j := by
  have hc : cj (inverseDensity P i)=inverseDensity P i := by
    apply ext; intro p
    change star (((chartDensity P i).val p)⁻¹)=((chartDensity P i).val p)⁻¹
    rw [chartDensity,chart_hessian_det,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  have hh := hessian_hermitian (potential_conj P i)
  have c : cj (cofactor (hessianEntry (potentialField P i)) j l)=
      cofactor (hessianEntry (potentialField P i)) l j := by
    have hj : j=0 ∨ j=1 := by omega
    have hl : l=0 ∨ l=1 := by omega
    rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
      simp only [cofactor,Matrix.cons_val_zero,Matrix.cons_val_one,cj_neg,hh]
  simp only [chartInverse,cj_mul,cj_C,hc,c]
  norm_num

theorem density_times_inverse (P : BackgroundScale) (i : ChartIndex) (j l : Fin 2) :
    chartDensity P i*chartInverse P i j l=C (1/2)*cofactor (hessianEntry (potentialField P i)) j l := by
  apply ext; intro p
  change (chartDensity P i).val p * (1/2*((chartDensity P i).val p)⁻¹*
    (cofactor (hessianEntry (potentialField P i)) j l).val p)=_
  simp only [atPoint_apply,mul_apply,C_apply]
  field_simp [chartDensity_ne_zero P i p]

theorem chart_cofactor_closed (P : BackgroundScale) (i : ChartIndex) :
    cofactorClosed (chartDensity P i) (chartInverse P i) := by
  intro j
  rw [density_times_inverse,density_times_inverse]
  simp only [B,W_mul,W_C,zero_mul,zero_add,←mul_add]
  change C (1/2)*(B 0 _+B 1 _)=0
  rw [hessian_cofactor_div,mul_zero]

theorem chart_mass (P : BackgroundScale) (i : ChartIndex) :
    chartDensity P i*det (chartInverse P i)=C (1/4) := by
  let G := hessianEntry (potentialField P i)
  have co (j l : Fin 2) (p : C2) : (chartInverse P i j l).val p=
      1/2*((chartDensity P i).val p)⁻¹*(cofactor G j l).val p := rfl
  apply ext; intro p
  simp only [atPoint_apply,mul_apply,det,sub_apply,co,C_apply,cofactor,
    Matrix.cons_val_zero,Matrix.cons_val_one,neg_apply]
  have Dnz := chartDensity_ne_zero P i p
  have d : (chartDensity P i).val p=(G 0 0).val p*(G 1 1).val p-(G 0 1).val p*(G 1 0).val p := rfl
  field_simp [Dnz]
  rw [d]
  ring

theorem chartInverse_matrix (P : BackgroundScale) (i : ChartIndex) (p : C2) :
    (Matrix.of fun j l => (chartInverse P i j l).val p) =
      ((2*((P.chartMatrix i p).determinant:ℂ))⁻¹) • (P.chartMatrix i p).matrix.adjugate := by
  funext j l
  have hj : j=0 ∨ j=1 := by omega
  have hl : l=0 ∨ l=1 := by omega
  have e : (inverseDensity P i).val p=(((P.chartMatrix i p).determinant:ℂ))⁻¹ := by
    change ((chartDensity P i).val p)⁻¹=_
    rw [chartDensity,chart_hessian_det]
  rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
    simp only [chartInverse,mul_apply,C_apply,e,cofactor,Matrix.cons_val_zero,Matrix.cons_val_one,
      neg_apply,chart_hessian,Matrix.adjugate_fin_two,Matrix.smul_apply,smul_eq_mul,
      Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,mul_inv_rev] <;> ring

theorem chartInverse_metric (P : BackgroundScale) (i : ChartIndex) (p : C2) :
    (Matrix.of fun j l => (chartInverse P i j l).val p)*(P.chartMatrix i p).matrix=
      (1/2:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [chartInverse_matrix,Matrix.smul_mul,Matrix.adjugate_mul,MetricRigidity.determinant_matrix,smul_smul]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr (chart_hessian_det_pos P i p).ne']

theorem chart_scalar_hodge (P : BackgroundScale) (i : ChartIndex) (f g : Scalar) :
    let D := chartDensity P i
    let H := chartInverse P i
    let v := holGradient f + partner H (holGradient g)
    curl v=cj (barDiv (raise H (holGradient g))) ∧
      D*gauge H v=barDiv (multiplyVec D (raise H (holGradient f))) :=
  scalar_hodge_rows (inverse_hermitian P i) (chart_cofactor_closed P i) (chart_mass P i) f g

end Ricci5.Kummer.Wirtinger
