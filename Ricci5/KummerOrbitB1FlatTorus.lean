import Ricci5.KummerOrbitB1InUnits
import Ricci5.KummerFlatBall
import Ricci5.KummerCoreArithmetic

/-!
B1. Work in an oriented orthonormal hyper-Kähler frame of the universal
cover. No orthogonality, volume, or lower injectivity bound is required of
the period lattice. All smallness thresholds may depend on the fixed torus.
-/
noncomputable section
open Set Function
namespace Ricci5.Kummer.Forms.IndependentMarking

variable {c C : ℝ}

/-- Period-matrix version. The projection is unchanged under the choice
of length unit used in the construction. -/
theorem b1_flat_torus (A : PeriodMap) (hc : 0 < c) (hC : 0 < C) :
    letI := A.shape
    (∀ x, wrap (A.lengthUnit⁻¹ • x) = A.projection x) ∧
    KummerK3 ∧ Length.B1 A.lengthUnit c C := by
  let := A.shape
  exact ⟨A.project_in_units,kummer_k3,
    Length.b1_in_units A.lengthUnit_pos hc hC (by unfold fixedS; core_bound)⟩

/-- B1 for the Kummer resolution of ℝ⁴/L modulo sign, with every
quantity stated in the length units of the input lattice. The marked
resolution is fixed before the scale, central periods or parameters
are chosen. -/
theorem b1_lattice (L : Submodule ℤ Hopf.Source) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : 0 < c) (hC : 0 < C) :
    let A := PeriodMap.ofLattice L
    letI := A.shape
    PeriodMap.MarkedResolution L ∧ Length.B1 A.lengthUnit c C := by
  exact ⟨PeriodMap.marked_resolution L,(b1_flat_torus (PeriodMap.ofLattice L) hc hC).2.2⟩

/-- B1 with no initial coordinates. Both the fixed exterior and the exact
family use the same isometric identification of the input hyper-Kähler
space. The two anti-commuting isometric complex structures determine
the third and the orientation. -/
theorem b1_hyperkahler {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (H : FlatHyperKahler V)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (hc : 0 < c) (hC : 0 < C) :
    let A := H.periodMap L
    letI := A.shape
    H.Presentation L ∧ KummerK3 ∧ Length.B1 A.lengthUnit c C ∧
    0 < H.injectivityCut L ∧
    (∀ b a N, 0 ≤ N*a → N*a < H.injectivityCut L →
      Length.core A.lengthUnit b a N = blowdown ⁻¹' H.tipBall L b (N*a)) ∧
    (∀ b r, 0 ≤ r → r < H.injectivityCut L →
      ∀ j q, blowdown (chartParam b j q) ∈ H.tipBall L b r ↔
        Length.distanceToBolt A.lengthUnit q ≤ r) ∧
      ∀ {P : BackgroundScale} {R : ℝ} (t : ModeSlice P R) (i : Fin 3) (w : Torus)
          (p : CanonicalForm.C2) (x y : V),
        Length.model A.lengthUnit t i (.window w) p
          ![H.coords A.lengthUnit x,H.coords A.lengthUnit y] = H.form i x y := by
  intro A
  let := A.shape
  refine ⟨H.presentation L,kummer_k3,(b1_lattice (H.lattice L) hc hC).2,
    H.cut_pos L,fun b _ _ hr hs => H.closedBall_identity L b hr hs,
    fun b _ hr hs => H.radial_coordinates L b hr hs,?_⟩
  intro P R t i w p x y
  exact H.exterior_pullback t.M A.lengthUnit_pos w p i x y

end Ricci5.Kummer.Forms.IndependentMarking
