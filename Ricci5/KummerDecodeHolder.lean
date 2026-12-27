import Ricci5.KummerRegularWindowLimits

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth inverse coordinate and component maps for windows and shells.
The two imaginary entries in a real covector carry a minus sign. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry.Localize
open CanonicalForm CapMetric FibreWeight Concentration Schauder

theorem complex_coordinates_symm_c1 :
    ContDiff ℝ 1 (fun z : C2 => complexCoordinates.symm z) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

theorem covector_of_components_c1 : ContDiff ℝ 1 covectorOfComponents := by
  have ev (i : I) : ContDiff ℝ 1 (fun v : E => v i) := contDiff_apply ℝ ℝ i
  exact (Complex.equivRealProdCLM.symm.contDiff.comp ((ev 0).prodMk (ev 1).neg)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp ((ev 2).prodMk (ev 3).neg))

theorem covector_of_components (z : C2) : covectorOfComponents (coneComponent z) = z := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [covectorOfComponents,coneComponent,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons]

end Ricci5.Kummer.RealGeometry.Localize

