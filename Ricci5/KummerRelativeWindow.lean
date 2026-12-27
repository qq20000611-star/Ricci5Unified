import Ricci5.KummerConePhysicalLift
import Ricci5.KummerRoughShell
import Ricci5.EguchiHansonShell

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Normalized cone centers form a compact set in real coordinates.
Their closed quarter-balls stay uniformly away from the vertex, even
when distance is measured with the coordinate supremum norm. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open CapMetric FibreWeight EHMaximum.RealChart Schauder

def unitCenters : Set E := {x | flatNorm (coord.symm x) = 1}

private theorem mass_eq (x : E) : flatNorm (coord.symm x) = Hopf.mass x := flat_mass x

theorem unitCenters_compact : IsCompact unitCenters := by
  have eq : unitCenters = Hopf.mass ⁻¹' Icc (1:ℝ) 1 := by
    ext x
    change flatNorm (coord.symm x) = 1 ↔ Hopf.mass x ∈ Icc (1:ℝ) 1
    rw [mass_eq,Icc_self,mem_singleton_iff]
  rw [eq]
  exact FlatCone.shell_compact 1 1

theorem unitCenters_lower {x y : E} (hx : x ∈ unitCenters)
    (hy : y ∈ closedBall x (1/4)) : (1:ℝ)/16 ≤ flatNorm (coord.symm y) := by
  have h : Hopf.mass x = (1:ℝ)^2 := (mass_eq x).symm.trans
    ((show flatNorm (coord.symm x) = 1 from hx).trans (one_pow 2).symm)
  rw [mass_eq]
  exact (by norm_num : (1:ℝ)/16 ≤ (1/2)^2).trans
    (FlatCone.Exterior.mass_lower one_pos h hy)

end Ricci5.Kummer.RealGeometry
