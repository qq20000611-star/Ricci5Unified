import Ricci5.KummerFlatProjection
import Ricci5.KummerOrbitWindow

/-! The exterior coordinates and exterior model pull back to the original data. -/
noncomputable section
open Function Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.Kummer
open Forms CanonicalForm PeriodFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace FlatHyperKahler
open Forms.IndependentMarking Hopf MeasureTheory
variable (H : FlatHyperKahler V)

theorem window_triple [FlatShape] (M : IndependentMarking) (w : Torus)
    (p : C2) (i : Fin 3) (v u : C2) :
    M.markedTest (component i) (.window w) p ![v,u] = euclidean (component i) v u := by
  have val : M.markedTest (component i) (.window w) p ![v,u] =
      dOne (referenceOne (M.tip (index (.window w))).scale (.window w) (component i)) p ![v,u] :=
    bundled_apply ((M.tip (index (.window w))).field_exact (component i) (.window w) p) _ _
  rw [val,reference_value]
  rfl

theorem exterior_pullback [FlatShape] (M : IndependentMarking) {l : ℝ} (hl : 0 < l)
    (w : Torus) (p : C2) (i : Fin 3) (x y : V) :
    l^2 * M.markedTest (component i) (.window w) p ![H.coords l x,H.coords l y] =
      H.form i x y := by
  let v := quat.symm (H.frame.symm x)
  let u := quat.symm (H.frame.symm y)
  rw [H.coords_apply,H.coords_apply]
  have he : ![l⁻¹ • v,l⁻¹ • u] = fun j : Fin 2 => l⁻¹ • ![v,u] j := by
    funext j;fin_cases j <;> rfl
  rw [he,ContinuousAlternatingMap.map_smul_univ _ (fun _ => l⁻¹),
    Fin.prod_univ_two,smul_eq_mul,window_triple,H.flat_pull]
  field_simp

variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

theorem window_coordinates (x z : V) :
    let A := H.periodMap L
    letI := A.shape
    ∀ hz : H.coords A.lengthUnit z ∈ windowDomain (H.wrapV L x),
      blowdown (windowParam (H.wrapV L x) ⟨H.coords A.lengthUnit z,hz⟩) =
        H.orbifold L (x+z) := by
  intro A
  let := A.shape
  intro hz
  change quotientPoint (H.wrapV L x + periods (H.coords A.lengthUnit z)) =
    quotientPoint (H.wrapV L (x+z))
  rw [H.periods_coords L,map_add]

end FlatHyperKahler
end Ricci5.Kummer
