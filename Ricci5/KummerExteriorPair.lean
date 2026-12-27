import Ricci5.KummerRealMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! With the same gluing radius, varying the Eguchi–Hanson scale leaves
the actual tangent metric unchanged on the full exterior region. -/
noncomputable section
open Bundle Set
open scoped Manifold
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm

theorem exterior_energy_eq (P Q : BackgroundScale) (h : Q.S = P.S)
    {y : Resolved} (hy : y ∈ exterior P.S) (v : SurfaceTangent y) :
    Q.energy y v = P.energy y v := by
  let F := P.frame y
  have hp : y ∈ F.index.active P.S := P.frame_active y
  have hq : y ∈ F.index.active Q.S := by rw [h]; exact hp
  have ext : F.index.param F.parameter ∈ exterior P.S := F.at_point.symm ▸ hy
  rw [Q.energy_in_frame F hq, P.energy_in_frame F hp, h,
    F.index.background_on_exterior Q.a P.hS P.fit F.parameter ext,
    F.index.background_on_exterior P.a P.hS P.fit F.parameter ext]

theorem exterior_pairing_eq (P Q : BackgroundScale) (h : Q.S = P.S)
    {y : Resolved} (hy : y ∈ exterior P.S) (v w : TangentSpace realModel y) :
    pairing Q y v w = pairing P y v w := by
  simp only [pairing, BackgroundScale.metric, exterior_energy_eq P Q h hy]

end Ricci5.Kummer.RealGeometry
