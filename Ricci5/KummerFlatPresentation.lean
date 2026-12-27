import Ricci5.KummerFlatWindow

/-! Complete identification with the supplied flat hyper-Kähler torus. -/
noncomputable section
open Function Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.Kummer
open Forms CanonicalForm PeriodFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace FlatHyperKahler
open Forms.IndependentMarking Hopf MeasureTheory
variable (H : FlatHyperKahler V)

variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

structure Presentation : Prop where
  isometric : ∀ x, ‖H.axes x‖^2 = mass x
  triple : ∀ i x y, H.form i (H.frame x) (H.frame y) = flatForm (component i) x y
  lattice : ∀ x, x ∈ H.lattice L ↔ H.axes x ∈ L
  covolume : ∀ [MeasurableSpace V] [BorelSpace V],
    (H.periodMap L).lengthUnit ^ 4 = ZLattice.covolume L
  torus : ∀ x, H.identify L (QuotientAddGroup.mk x) = H.wrapV L x
  sign : ∀ x, H.identify L (-x) = -H.identify L x
  quotient : Topology.IsQuotientMap (H.orbifold L)
  orbits : ∀ x y, H.orbifold L x = H.orbifold L y ↔ x-y ∈ L ∨ x+y ∈ L
  marked : PeriodMap.MarkedResolution (H.lattice L)
  coordinates : ∀ x z : V,
    let A := H.periodMap L
    letI := A.shape
    ∀ hz : H.coords A.lengthUnit z ∈ windowDomain (H.wrapV L x),
      blowdown (windowParam (H.wrapV L x) ⟨H.coords A.lengthUnit z,hz⟩) =
        H.orbifold L (x+z)
  exterior :
    let A := H.periodMap L
    letI := A.shape
    ∀ (M : IndependentMarking) w p i x y,
    A.lengthUnit^2 * M.markedTest (component i) (.window w) p
      ![H.coords A.lengthUnit x,H.coords A.lengthUnit y] = H.form i x y

theorem presentation : H.Presentation L where
  isometric := H.axes_norm
  triple := H.frame_form
  lattice := H.mem_lattice L
  covolume := H.lengthUnit_four L
  torus := H.identify_mk L
  sign := map_neg _
  quotient := H.orbifold_quotient L
  orbits := H.orbifold_eq L
  marked := PeriodMap.marked_resolution _
  coordinates := H.window_coordinates L
  exterior := by
    intro A
    let := A.shape
    exact fun M => H.exterior_pullback M A.lengthUnit_pos

end FlatHyperKahler
end Ricci5.Kummer
