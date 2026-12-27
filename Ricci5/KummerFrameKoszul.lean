import Ricci5.KummerFrameKoszulBasis
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Formula

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! In a commuting local frame the intrinsic Levi-Civita connection
has the Christoffel coefficients obtained by differentiating the
coordinate Gram matrix. The frame may be used on any of the three
regions of the resolved surface. -/
noncomputable section
open Bundle Manifold Set IsManifold
open scoped Manifold ContDiff Bundle Matrix
open DifferentialGeometry.Geometry.Connection DifferentialGeometry
namespace Ricci5.Kummer.RealGeometry
open LocalMetric

/-- Identification of the local connection on the original, unscaled
Kummer metric. The derivative input is pointwise. -/
theorem frame_koszul {P : BackgroundScale} {x : Resolved}
    {X : Fin 4 → (y : Resolved) → TangentSpace realModel y}
    {g : CoordinateSpace 4 → CoordinateMatrix 4} {q : CoordinateSpace 4}
    (hd : ∀ i, MDifferentiableAt realModel realModel.tangent
      (fun y => (⟨y, X i y⟩ : TangentBundle realModel Resolved)) x)
    (hc : ∀ i j, VectorField.mlieBracket realModel (X i) (X j) x = 0)
    (hp : (g q).PosDef)
    (he : ∀ i j, g q i j = (smoothMetric P).inner x (X i x) (X j x))
    (dh : ∀ k i j, partialDeriv (fun z => g z i j) k q =
      mfderiv realModel 𝓘(ℝ,ℝ) (fun y => (smoothMetric P).inner y (X i y) (X j y)) x (X k x))
    (i j : Fin 4) :
    leviCivitaConnectionOfMetric (I:=realModel) (smoothMetric P) (X j) x (X i x) =
      ∑ l, christoffel g q l i j • X l x := by
  let G := smoothMetric P
  let u := leviCivitaConnectionOfMetric (I:=realModel) G (X j) x (X i x)
  let v := ∑ l, christoffel g q l i j • X l x
  have hspan := frame_span (b:=fun k => X k x) hp he
  have h : (G.inner x u).toLinearMap = (G.inner x v).toLinearMap := by
    apply LinearMap.ext_on_range hspan
    intro k
    change G.inner x u (X k x) = G.inner x v (X k x)
    have ks := leviCivitaConnectionOfMetric_inner_eq_koszulScalar
      (I:=realModel) G (X i) (X j) (X k) x (hd i) (hd j) (hd k)
    have es : (fun y => G.inner y (X k y) (X i y)) =
        fun y => G.inner y (X i y) (X k y) := funext fun y => G.symm y _ _
    rw [koszulScalar, es, hc, hc, hc, map_zero, map_zero, map_zero,
      sub_zero, add_zero, add_zero] at ks
    calc
      G.inner x u (X k x) = firstKind g q k i j := by
        rw [firstKind, dh, dh, dh]
        exact ks
      _ = ∑ l, g q k l * christoffel g q l i j := (lower_gamma hp k i j).symm
      _ = G.inner x v (X k x) := by
        rw [G.symm x v]
        unfold v
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [map_smul, smul_eq_mul, he, mul_comm]
  exact SmoothRiemannianMetric.eq_of_inner_eq G (fun z => LinearMap.congr_fun h z)

end Ricci5.Kummer.RealGeometry
