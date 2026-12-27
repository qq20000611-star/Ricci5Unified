import Ricci5.KummerCoordinateBasis
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The oriented coordinate frame and the Pfaffian of a real two-form. -/
noncomputable section
namespace Ricci5.Kummer.Forms
open CanonicalForm

def pf (B : C2 → C2 → ℝ) (v : Fin 4 → C2) : ℝ :=
  B (v 0) (v 1)*B (v 2) (v 3)-B (v 0) (v 2)*B (v 1) (v 3)+B (v 0) (v 3)*B (v 1) (v 2)

def oriented : Fin 4 → C2 := ![(1,0),(Complex.I,0),(0,1),(0,Complex.I)]

end Ricci5.Kummer.Forms
