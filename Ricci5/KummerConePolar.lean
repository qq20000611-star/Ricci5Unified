import Ricci5.KummerPolarMatrix
import Ricci5.KummerHermitianForms

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pointwise positive definiteness of the real polarized cone tensor.
Its two weighted complex squares cannot vanish simultaneously away
from the vertex, by the flat Lagrange identity. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric Concentration.Physical.CutMetric

theorem cone_polar_positive {Q D : ℝ} {z : C2} (hq : 0 < Q) (hd : 0 < D)
    (hz : 0 < flatNorm z) : (polar (flatEnergy Q D z)).PosDef := by
  let H : HermitianCoframe :=
    ⟨z.1 • LinearMap.snd ℂ ℂ ℂ - z.2 • LinearMap.fst ℂ ℂ ℂ,
     star z.1 • LinearMap.fst ℂ ℂ ℂ + star z.2 • LinearMap.snd ℂ ℂ ℂ,
     Q/(flatNorm z)^2,D/Q⟩
  apply polar_pos (q := flatEnergy Q D z) (H := H)
    (B := ContinuousLinearMap.id ℂ C2) (fun _ => rfl)
  intro v hv
  have hi := div_pos hq (sq_pos_of_pos hz)
  have hj := div_pos hd hq
  have pos := mul_pos hz (flatNorm_positive hv)
  rw [← flat_lagrange_identity] at pos
  unfold flatEnergy
  by_cases h : 0 < Complex.normSq (area z v)
  · exact add_pos_of_pos_of_nonneg (mul_pos hi h) (mul_nonneg hj.le (Complex.normSq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hi.le (Complex.normSq_nonneg _))
      (mul_pos hj (by linarith only [pos,h]))

end Ricci5.Kummer.RealGeometry
