import Ricci5.KummerCriticalBalance
import Ricci5.KummerLinkSharp

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Absorption for any measurable family of regular EH links with a controlled outer error. The Kummer change of variables and the two comparison hypotheses are separate obligations. -/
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

open RealGeometry.GaugeWeight (radiusAt radius_lower)


open Ricci5.EguchiHanson.Link
open Ricci5.EguchiHanson.Link.Mode

open Ricci5.EguchiHanson

def linkAdmissible (v : Form) : Prop :=
  (∀ j, ContinuousOn (Link.exterior v j) Link.box) ∧
  IntegrableOn (Link.Mode.density v) Link.box ∧
  |Link.integral (Link.Mode.wedge v)| ≤ Link.integral (Link.Mode.density v)

theorem finite_link_admissible {ι : Type*} (s : Finset ι) (w : ι → Link.Mode.Wave)
    (hs : SeriesOK s w) : linkAdmissible (Link.Mode.form s w) :=
  ⟨exterior_cont s w, density_int s w hs, link_estimate s w hs⟩

variable {I : Type*} [MeasurableSpace I] (μ : Measure I) (a r δ : I → ℝ) (u : I → Form)

def linkFluxSize (i : I) :=
  |deriv (Link.Mode.power (δ i)) (r i) * Link.integral (Link.Mode.wedge (u i))|

def linkCost (i : I) :=
  Link.Mode.power (δ i) (r i) * Link.integral (Link.Mode.tangential (a i) (r i) (u i))

theorem link_family_bound
    (reg : ∀ᵐ i ∂μ, 0 < a i ∧ a i < r i ∧ 0 ≤ δ i ∧
      linkAdmissible (u i))
    (ic : Integrable (linkCost a r δ u) μ) (ifx : Integrable (linkFluxSize r δ u) μ) :
    (∫ i, linkFluxSize r δ u i ∂μ) ≤ 3/4 * ∫ i, linkCost a r δ u i ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae ifx (ic.const_mul _)
  filter_upwards [reg] with i hi
  obtain ⟨ha,hr,hd,ht⟩ := hi
  obtain ⟨hc,he,hh⟩ := ht
  unfold linkFluxSize linkCost
  rw [← mul_assoc]
  exact weighted_link ha hr hd (u i) hc he hh

theorem critical_links_absorb (M : IndependentMarking) {R B L D : ℝ} (β : SmoothPotentialTriple)
    (reg : ∀ᵐ i ∂μ, 0 < a i ∧ a i < r i ∧ 0 ≤ δ i ∧
      linkAdmissible (u i))
    (ic : Integrable (linkCost a r δ u) μ) (ifx : Integrable (linkFluxSize r δ u) μ)
    (window : M.criticalNegative (R^8) β ≤ M.criticalFlux R β + (B+L)*(errorSize (R^8))^2)
    (area : (∫ i, linkCost a r δ u i ∂μ) ≤ M.criticalNegative (R^8) β + B*(errorSize (R^8))^2)
    (outer : M.criticalFlux R β ≤ (∫ i, linkFluxSize r δ u i ∂μ) + D*(errorSize (R^8))^2) :
    M.criticalNegative (R^8) β ≤ (7*B+4*L+4*D)*(errorSize (R^8))^2 ∧
    M.criticalFlux R β ≤ (6*B+3*L+4*D)*(errorSize (R^8))^2 := by
  have h := link_family_bound μ a r δ u reg ic ifx
  constructor <;> linarith only [h, window, area, outer]

end Ricci5.Kummer.Forms.IndependentMarking
