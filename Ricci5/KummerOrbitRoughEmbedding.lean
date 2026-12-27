import Ricci5.KummerOrbitRoughAdvance

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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


set_option synthInstance.maxSize 8192
open Metric


local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem smooth_of_all_orders {U : C2 → ChartTriple} (c : ContinuousOn U modeBall)
    (h : ∀ o : C2, ∀ ρ : ℝ, closedBall o ρ ⊆ modeBall → ∀ n : ℕ, TripleOrder n o ρ U) :
    ContDiffOn ℝ ∞ U modeBall := by
  apply contDiffOn_infty.mpr
  intro n
  apply contDiffOn_pi.mpr
  intro j x hx
  obtain ⟨ρ,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  have inc := ball_subset_closedBall.trans sub
  obtain ⟨F,s,e⟩ := (tripleOrder_iff.mp (h x ρ sub (n+3)) j).representative
  have ct : ContinuousOn (fun z => U z j) (ball x ρ) :=
    (continuous_apply j).comp_continuousOn (c.mono inc)
  have eq := Measure.eqOn_open_of_ae_eq e.symm isOpen_ball ct s.continuousOn
  exact ((s.congr eq).contDiffAt (ball_mem_nhds x rp)).contDiffWithinAt

end Ricci5.Kummer.Forms.IndependentMarking
