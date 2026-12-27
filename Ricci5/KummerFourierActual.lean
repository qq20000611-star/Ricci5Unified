import Ricci5.KummerFourierComplete

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The round estimate on every regular slice of every realized marking. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

theorem actual_fourier (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (β : SmoothPotentialTriple) : M.angularProjections β := by
  intro b j P
  filter_upwards [ae_restrict_mem (radial_cell_meas P.a P.S)] with r hr
  obtain ⟨reg,ce,_,axes,_⟩ := M.actual_link_regular h (β.property j) b r hr
  exact Link.Mode.complete_projection ⟨reg,ce,axes⟩

theorem actual_round_link (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {w : RealCovector} (hw : SmoothCovector w) (b : Tip) :
    let P := (M.tip b).scale
    ∀ r ∈ radiiCell P.a P.S, roundLink (linkPull P.a r (.cap b false) w) := by
  intro P r hr
  obtain ⟨reg,ce,_,axes,est⟩ := M.actual_link_regular h hw b r hr
  exact est (Link.Mode.complete_projection ⟨reg,ce,axes⟩)

theorem actual_angular (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (β : SmoothPotentialTriple) : M.roundAngular β :=
  M.roundAngular_of_projections h (M.actual_fourier h β)

theorem actual_flux_bound (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {k A R : ℝ} (reg : M.ShiftRegion k A R)
    (ha : 0 < A) (β : SmoothPotentialTriple) :
    |M.shiftedFlux k A R β| ≤ 3/4 * M.weightedTotal A β :=
  round_flux_bound h reg ha (M.actual_angular h β)

end Ricci5.Kummer.Forms.IndependentMarking
