import Ricci5.KummerRoundApproximation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Unconditional angular regularity on the actual family and a sufficient Fourier approximation criterion. -/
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

theorem actual_link_regular (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {w : RealCovector} (hw : SmoothCovector w) (b : Tip) :
    let P := (M.tip b).scale
    ∀ r ∈ radiiCell P.a P.S,
      let u := smoothLink P.a r b w
      Link.Regular u ∧ ContinuousOn (Link.Mode.density u) Link.box ∧
      IntegrableOn (Link.Mode.density u) Link.box ∧
      (∀ z ∈ Link.box, Real.sin z.1 = 0 →
        Link.exterior u 0 z = 0 ∧ Link.exterior u 2 z + Real.cos z.1 * Link.exterior u 1 z = 0) ∧
      (Link.Mode.projectionApproximation u → roundLink (linkPull P.a r (.cap b false) w)) := by
  intro P r hr u
  obtain ⟨_,_,bd⟩ := M.round_envelope h hw
  have reg := smoothLink_regular P b hw hr
  have ce := (bd b r hr).continuous reg
  have hi := ce.integrableOn_compact (μ:=volume) Link.compact_box
  refine ⟨reg,ce,hi,fun _ hz hs => (bd b r hr).poles hz hs,?_⟩
  rw [roundLink_smooth_iff]
  exact Link.Mode.projected_helicity reg hi

def angularProjections (M : IndependentMarking) (β : SmoothPotentialTriple) : Prop :=
  ∀ b j, let P := (M.tip b).scale
    ∀ᵐ r ∂volume.restrict (radiiCell P.a P.S),
      Link.Mode.projectionApproximation (smoothLink P.a r b (β.val j))

theorem roundAngular_of_projections (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {β : SmoothPotentialTriple} (ap : M.angularProjections β) :
    M.roundAngular β := by
  intro b j P
  filter_upwards [ap b j,ae_restrict_mem (radial_cell_meas P.a P.S)] with r ha hr
  exact (M.actual_link_regular h (β.property j) b r hr).2.2.2.2 ha

end Ricci5.Kummer.Forms.IndependentMarking
