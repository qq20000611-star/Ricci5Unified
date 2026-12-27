import Ricci5.KummerPathSimple
import Ricci5.KummerSurfaceArea

/-! The Kummer surface used for all scales and all markings. -/
noncomputable section
open Set Function Topology
open scoped Manifold
namespace Ricci5.Kummer
open CanonicalForm
variable [flatShapeData : FlatShape]

/-- Intrinsic K3 data: a compact simply connected complex surface with a
nowhere vanishing holomorphic two-form. Holomorphicity is recorded by
constant coefficients on the entire constructing atlas. The resolution
and the identification of every exceptional sphere are specified as well. -/
structure KummerK3 : Prop where
  compact : CompactSpace Resolved
  hausdorff : T2Space Resolved
  countable : SecondCountableTopology Resolved
  connected : SimplyConnectedSpace Resolved
  complexSurface : IsManifold 𝓘(ℂ,C2) ⊤ Resolved
  alternating : ∀ (y : Resolved) (u v w : SurfaceTangent y) (c : ℂ),
    surfaceArea y u (v+w) = surfaceArea y u v + surfaceArea y u w ∧
    surfaceArea y u (c • v) = c*surfaceArea y u v ∧ surfaceArea y v u = -surfaceArea y u v
  trivialization : ∀ (i : ChartIndex) (p : i.domain) (v w : C2),
    surfaceArea (i.param p) ((i.atParam p).components.symm v) ((i.atParam p).components.symm w) =
      i.areaCoefficient * area v w
  nonvanishing : ∀ y : Resolved, ∃ v w, surfaceArea y v w ≠ 0
  sixteen : Fintype.card Tip = 16
  distinct : Injective tipPoint
  regularPart : ∀ y : blowdown ⁻¹' regular, (regularHomeomorph y).val = blowdown y
  exceptional : ∀ (b : Tip) (v : Hopf.Sphere), (boltHomeomorph b v).val = bolt b v

theorem kummer_k3 : KummerK3 where
  compact := inferInstance
  hausdorff := inferInstance
  countable := inferInstance
  connected := Forms.IndependentMarking.Paths.resolved_simply_connected
  complexSurface := inferInstance
  alternating := surfaceArea_alternating
  trivialization := surfaceArea_chart_coordinates
  nonvanishing := surfaceArea_nowhere_zero
  sixteen := card_tip
  distinct := quotient_tip_injective
  regularPart _ := rfl
  exceptional _ _ := rfl

end Ricci5.Kummer
