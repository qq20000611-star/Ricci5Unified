import Ricci5.KummerBackgroundFredholm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A germ of a real four-dimensional parametrization of the resolution.
Both metric and covector tests are imposed on a neighbourhood, since
the comparison of rough Laplacians uses derivatives of these identities. -/
noncomputable section
open Bundle Manifold Set Filter Topology Function Matrix
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Concentration Concentration.Physical
open EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

/-- Input in the original holomorphic atlas, independent of the
intrinsic Levi-Civita connection. -/
structure RoughSite (P : BackgroundScale) (g : R → Mat) (u : OneForm → R → R)
    (q : R) where
  index : ChartIndex
  param : R → C2
  smooth : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ (⊤ : ℕ∞) param z
  bij : Bijective (fderiv ℝ param q)
  data : ∀ᶠ z in 𝓝 q, ∃ p : index.domain, param z = p.val ∧
    Represents P.energy (fun v => (index.atParam p).components.symm
      (fderiv ℝ param z (coord v))) (g z) ∧
    ∀ (w : OneForm) (v : C2), u w z ⬝ᵥ coord v =
      (w (index.param p) ((index.atParam p).components.symm
        (fderiv ℝ param z (coord v)))).re

end Ricci5.Kummer.RealGeometry
