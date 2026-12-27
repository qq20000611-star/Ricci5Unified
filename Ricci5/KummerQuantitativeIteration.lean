import Ricci5.KummerNonlinearIteration
import Ricci5.KummerMongeHolder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual smooth Poisson iterates satisfy pointwise and two-point
quadratic residual estimates, in the physical metric frames of the cap. -/
noncomputable section
open Set
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open Forms

def iterationResidual (P : BackgroundScale) (n : ℕ) (x : Resolved) : ℝ :=
  mongeDensity P (iteratedPotential P (n+1)) 1 x-
    multiplier P (nonlinearDatum P (iteratedPotential P n))*(P.relativeDensity x)⁻¹

def iterateEntries (P : BackgroundScale) (n : ℕ) {y : Resolved} (F : SurfaceFrame y) : FormEntries :=
  physicalEntries P F (exactKahlerChart F (iteratedPotential P n))

theorem iterationResidual_frame (P : BackgroundScale) (n : ℕ) {y : Resolved} (F : SurfaceFrame y)
    (ha : y ∈ F.index.active P.S) :
    iterationResidual P n y=entryPf (iterateEntries P (n+1) F)-entryPf (iterateEntries P n F) := by
  rw [iterationResidual,iterate_residual,quadratic_in_physical_basis P (iteratedPotential P (n+1)).contMDiff F ha,
    quadratic_in_physical_basis P (iteratedPotential P n).contMDiff F ha]; rfl

theorem iterationResidual_bound (P : BackgroundScale) (n : ℕ) {y : Resolved} (F : SurfaceFrame y)
    (ha : y ∈ F.index.active P.S) :
    |iterationResidual P n y|  ≤  3*(‖iterateEntries P (n+1) F‖+‖iterateEntries P n F‖)*
      ‖iterateEntries P (n+1) F-iterateEntries P n F‖ := by
  rw [iterationResidual_frame P n F ha]; exact entryPf_difference .. 

theorem iterationResidual_holder (P : BackgroundScale) (n : ℕ) {x y : Resolved}
    (F : SurfaceFrame x) (H : SurfaceFrame y) (hx : x ∈ F.index.active P.S) (hy : y ∈ H.index.active P.S)
    {M K m k h : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ m)
    (ha : ‖iterateEntries P (n+1) F‖ ≤ M) (hd : ‖iterateEntries P n H‖ ≤ M)
    (hab : ‖iterateEntries P (n+1) F-iterateEntries P n F‖ ≤ m)
    (hcd : ‖iterateEntries P (n+1) H-iterateEntries P n H‖ ≤ m)
    (hac : ‖iterateEntries P (n+1) F-iterateEntries P (n+1) H‖ ≤ K*h)
    (hbd : ‖iterateEntries P n F-iterateEntries P n H‖ ≤ K*h)
    (hdiff : ‖(iterateEntries P (n+1) F-iterateEntries P n F)-
      (iterateEntries P (n+1) H-iterateEntries P n H)‖ ≤ k*h) :
    |iterationResidual P n x-iterationResidual P n y| ≤ 6*(M*k+m*K)*h := by
  rw [iterationResidual_frame P n F hx,iterationResidual_frame P n H hy]
  exact entryPf_holder hM hm ha hd hab hcd hac hbd hdiff

end Ricci5.Kummer.RealGeometry
