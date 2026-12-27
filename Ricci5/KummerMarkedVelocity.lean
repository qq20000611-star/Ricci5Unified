import Ricci5.KummerDiagonalHessian

/-! Passage from the marked classes to the explicit diagonal formula.
The map r selects fixed closed lifts, and standard P takes their
orthogonal representatives for the observation inner product. -/
noncomputable section
open Matrix Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Harmonic.Diagonal
open Ricci5.PeriodMoments.KummerGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
   (m : Marking Y) (r : Y →ₗ[ℝ] H) (P : Submodule ℝ H) [P.HasOrthogonalProjection]

def lift : Y →ₗ[ℝ] H :=
  (LinearMap.id - P.starProjection.toLinearMap).comp r

theorem lift_eq (x : Y) : lift r P x=standard P (r x) := rfl

theorem combine_plane (u v : Coeff) :
    combination (fun j => r (m.plane u j)) v =
      r (m.base v)+(u ⬝ᵥ v) • r m.total := by
  simp only [combination,Marking.plane,Marking.base,map_add,map_sum,map_smul,
    smul_add,smul_smul,Finset.sum_add_distrib,dotProduct,Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem plane_negative (u : Coeff) (c : ℝ) :
    r (c • m.orthogonal u)=negative (fun j => r (m.plane u j)) (r m.total) u c := by
  rw [negative,combine_plane,Marking.orthogonal,map_smul,map_add,map_smul,delta]
  module

theorem plane_velocity (u v : Coeff) (c : ℝ) :
    r ((8*c) • m.base v)=velocity (fun j => r (m.plane u j)) (r m.total) u v c := by
  rw [velocity,combine_plane,add_sub_cancel_right,map_smul]

variable {u : ℝ → Coeff} {v : Coeff} {t : ℝ}

theorem plane_derivative (du : ∀ j, HasDerivAt (fun s => u s j) (v j) t) (i) :
    HasDerivAt (fun s => r (m.plane (u s) i)) (r (v i • m.total)) t := by
  simp only [Marking.plane,map_add,map_smul]
  exact ((du i).smul_const (r m.total)).const_add _

theorem test_derivative (du : ∀ j, HasDerivAt (fun s => u s j) (v j) t) (c : ℝ) :
    HasDerivAt (fun s => r (c • m.orthogonal (u s))) (r ((8*c) • m.base v)) t := by
  have z : HasDerivAt (fun s => r (m.base (u s))) (r (m.base v)) t := by
    simp only [Marking.base,map_add,map_smul,Fin.sum_univ_three]
    exact (((du 0).smul_const (r (m.e 0))).add ((du 1).smul_const (r (m.e 1)))).add ((du 2).smul_const (r (m.e 2)))
  have e := ((z.const_smul (8:ℝ)).const_add (r m.total)).const_smul c
  rw [smul_smul,mul_comm c] at e
  simpa only [Marking.orthogonal,map_smul,map_add] using! e

end Ricci5.PeriodMoments.Harmonic.Diagonal
