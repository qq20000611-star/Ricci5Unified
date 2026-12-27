import Ricci5.KummerB2
import Ricci5.KummerB2BuildPhysical
import Ricci5.KummerB2MarkedK3

/-! # B2 on the smooth Kummer surface -/

noncomputable section
open Set Metric MeasureTheory
namespace Ricci5.Kummer
open AxialGauge AxialGauge.Intrinsic

variable [FlatShape]
private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

variable {Ω Λ ι : Type*} {m : ℕ} {ref : Intrinsic.Metric}
  {atlas : MetricAtlas Λ ι ref} {regions : ∀ l, Regions (atlas.P l)}
  {M : Marking atlas.atlas Ω m} {U : Region Ω m} {a : Ω → ℝ}
  {ρ : Radii a M.s} {P : M.Volumes U ρ Resolved} {V₀ : ℝ}

/-- B2 in a fixed marking by genuine K3 charts. Inputs comprise metric
geometry in the charts, the calibrated volume, parameter and scale bounds,
and the three limiting geometries. The operator on smooth sections, all
overlap laws and gluing, and the full solution are constructed. -/
theorem b2_k3 (aligned : atlas.Aligned regions)
    (limits : (MetricAtlas.physical aligned).Models) (inverse : atlas.SmoothInverse)
    (C : Presentation P)
    (parameter : ∀ w p, p ∈ U.dom w → (regions (M.idx w p)).scale.a = a w)
    (data : M.Inputs U a) (rf : M.RicciFlat U) (volume : 0 < V₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : M.Correction (U.below a ε),
      Marking.Conclusion (C.geometry.restrict (U.below_subset a ε)) B (P.factor V₀) V₀ :=
  b2 limits atlas.realization parameter C.geometry (atlas.glue inverse M) data rf volume

end Ricci5.Kummer
