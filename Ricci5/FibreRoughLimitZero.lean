import Ricci5.FibreRoughLimit

/-! Normalising a maximum and making the rescaled residual small are
tested with the same physical dual length as the one-form estimate. -/
noncomputable section
open Filter Topology Matrix
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => LocalMetric.partialDeriv
variable {d : ℕ} {ι : Type*} {L : Filter ι}
  {x : ι → CoordinateSpace d} {p : CoordinateSpace d}
  {A : ι → CoordinateSpace d → CoordinateMatrix d} {g : CoordinateSpace d → CoordinateMatrix d}
  {U : ι → CoordinateSpace d → CoordinateSpace d} {b : CoordinateSpace d → CoordinateSpace d}

namespace OneFormJetLimit

theorem nonzero_norm {v : CoordinateSpace d} (h : (g p).PosDef) (ne : v≠0) :
    0<Dilation.dualLength (g p) v := by
  have a := (Matrix.posDef_iff_dotProduct_mulVec.mp h.inv).2 ne
  rw [show star v=v by simp] at a
  exact Real.sqrt_pos.mpr a

theorem harmonic [L.NeBot] (B : OneFormJetLimit L x p U b)
    (J : MetricTwoJetLimit L x p A g) (h : (g p).PosDef)
    (e : Tendsto (fun u => Dilation.dualLength (A u (x u))
        (roughOne (A u) (U u) (x u))) L (𝓝 0)) :
    ∀ j, roughOne g b p j=0 := by
  have z := tendsto_nhds_unique (B.forcing J h.det_pos.ne') e
  have w : roughOne g b p=0 := Classical.byContradiction fun a => (nonzero_norm h a).ne' z
  exact fun j => congrFun w j

theorem marked [L.NeBot] (B : OneFormJetLimit L x p U b)
    (J : MetricTwoJetLimit L x p A g) (hn : (g p).det≠0)
    {c : ℝ} (hc : 0<c)
    (e : ∀ᶠ u in L, c≤Dilation.dualLength (A u (x u)) (U u (x u))) : b p≠0 := by
  have q := hc.trans_le (ge_of_tendsto (B.length J hn) e)
  intro hz
  simp [Dilation.dualLength,hz] at q

end OneFormJetLimit

end Ricci5.LocalMetric.ShiftedSlice
