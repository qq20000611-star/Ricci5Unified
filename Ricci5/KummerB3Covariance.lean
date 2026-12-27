import Ricci5.KummerB3Frames

/-!
# Tensoriality of the transverse linearization

Write the symbol as a single partial trace after reordering its four
covariant slots. This permits an arbitrary fixed frame for the estimates
and an orthonormal one for the integrated kernel identity.
-/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm


/-- For arguments k,l,i,j the permutation pattern is
(kijl+kjil−klij) − (jikl+jkil−jlik)
− ((iklj+ilkj−ijkl)+(jkli+jlki−jikl))/2. -/
def symbol (F : Second I) : Second I :=
  ((flipFirst (cyclic F)) + (cyclic (flipFirst (cyclic (cyclic (flipFirst F))))) - F) - ((cyclic (cyclic (flipFirst F))) + (cyclic (flipFirst (cyclic (cyclic F)))) - (cyclic (cyclic (cyclic (flipFirst (cyclic F)))))) -
  (1/2:ℝ) • (((cyclic (cyclic (flipFirst (cyclic F)))) + (flipFirst (cyclic (cyclic (flipFirst (cyclic F))))) - (cyclic (cyclic F))) + ((cyclic (cyclic (cyclic F))) + (cyclic (flipFirst (cyclic (flipFirst F)))) - (cyclic (cyclic (flipFirst F)))))

theorem symbol_apply (F : Second I) (k l i j : I) :
    symbol F k l i j =
    (koszul (F k) i j l - koszul (F j) i k l) -
      (koszul (F i) k l j + koszul (F j) k l i)/2 := by
  simp only [symbol,cyclic,flipFirst,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,koszul]
  ring

theorem four_symbol (E : Mat) (F : Second I) :
    four E (symbol F) = symbol (four E F) := by
  simp only [symbol,four_add,four_sub,four_smul,four_flip,four_cyclic]

theorem traced (b : Mat) (F : Second I) :
    trFour b (symbol F) = Matrix.of (principal b F) := by
  ext i j
  simp only [trFour,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,symbol_apply,Matrix.of_apply,
    principal,twiceLinear,deturck,gamma]
  simp only [← Finset.sum_div,mul_sub,mul_add,← mul_div_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

theorem natural {b E : Mat} (e : E*Eᵀ = b) (F : Second I) :
    pull E (Matrix.of (principal b F)) = Matrix.of (principal 1 (four E F)) := by
  rw [← traced,pull_trFour e,four_symbol,traced]

theorem principal_normal (F : Second I) :
    Matrix.of (principal 1 F) = twiceRicci F - Ricci5.PeriodMoments.PeriodForm.lie (dBianchi F) := by
  have W (i j : I) : deturck 1 (F i) j = dBianchi F i j := by
    simp [deturck,dBianchi,Matrix.one_apply,koszul]
    simp only [← Finset.sum_div,Finset.sum_add_distrib]
    ring
  have G (i j : I) : twiceLinear 1 F i j = twiceRicci F i j := by
    simp [twiceLinear,twiceRicci,gamma,Matrix.one_apply,koszul,dGamma]
    simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  ext i j
  rw [of_apply,principal,G,W,W]; rfl

theorem principal_is_lap {R : Curv} (r : FlatRicci R) (H : NormalData)
    (co : covariant R H.val H.dd) (sym : H.valᵀ=H.val) (h : ∀ i j, (H.dd i j)ᵀ=H.dd i j) :
    Matrix.of (principal 1 H.dd) = H.operator R := by
  rw [principal_normal,ricci_variation r co sym h,add_sub_cancel_right]; rfl

end Ricci5.Kummer.Projection.Tensor
