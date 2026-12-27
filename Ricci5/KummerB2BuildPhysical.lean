import Ricci5.KummerB2WeightedLengths

/-! # Realizing the three-limit problem with no assumed PDE for sections -/
noncomputable section
open Filter Topology Set Matrix
namespace Ricci5.Kummer.AxialGauge.Intrinsic
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open RealGeometry
open Schauder.SecondOrder.Change
open Concentration.Physical (rough_smul)
open Metric (ball)
local notation "∞" => (⊤ : ℕ∞)
variable [FlatShape] {Ω ι : Type*}
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical
variable {ref : Metric}

open Metric
namespace MetricAtlas
variable {a : MetricAtlas Ω ι ref} {regions : ∀ w, Regions (a.P w)}

theorem finite (h : a.Aligned regions) (w : Ω) (v : Section ref) (δ : ℝ) :
    ∃ B, atWeight (regions w).geom δ (form ref v) B := by
  let r := a.R/2
  have hr : r ∈ Ioo (0:ℝ) a.R := ⟨half_pos a.pos,half_lt_self a.pos⟩
  let U := fun i => a.chart w i '' ball 0 r
  have o i : IsOpen (U i) :=
    (a.chart w i).isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball hr.2.le).trans (a.source w i))
  have full : univ ⊆ ⋃ i, U i := by
    intro y _
    obtain ⟨i,e⟩ := a.center w y
    exact mem_iUnion.mpr ⟨i,0,mem_ball_self hr.1,e⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U o full
  obtain ⟨C,c,b⟩ := comparison h δ r hr
  have bound i : ∃ B, ∀ x ∈ closedBall (0:X) r, C*‖a.atlas.W δ w i v x‖ ≤ B := by
    have ht : ContinuousOn (fun x => C * ‖a.atlas.W δ w i v x‖) (closedBall 0 r) := by
      apply continuousOn_const.mul
      apply ContinuousOn.norm
      apply continuousOn_of_forall_continuousAt
      intro x hx
      change ContinuousAt (fun x => (a.s w i)^δ • a.read w i v x) x
      exact (continuousAt_pi.mpr fun j =>
        (a.smooth w i v j x (closedBall_subset_ball hr.2 hx)).continuousAt).const_smul ((a.s w i)^δ)
    obtain ⟨B,e⟩ := ((isCompact_closedBall _ _).image_of_continuousOn ht).bddAbove
    exact ⟨B,fun x hx => e ⟨x,hx,rfl⟩⟩
  choose B hb using bound
  obtain ⟨M,le⟩ := (s.finite_toSet.image B).bddAbove
  refine ⟨M,fun y => ?_⟩
  obtain ⟨i,hi,x,hx,rfl⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  have k := ball_subset_closedBall hx
  exact ((b w i v x k).2.trans (hb i x k)).trans (le ⟨i,hi,rfl⟩)

def physical (h : a.Aligned regions) : PhysicalAtlas a.atlas where
  geom w := (regions w).geom
  form _ := form ref
  faithful _ := read_injective
  realizes w v := (regions w).equations (reindex ref (a.P w) v)
  point w i := a.chart w i
  cover := a.center
  finite := finite h
  compare := comparison h

end MetricAtlas

end Ricci5.Kummer.AxialGauge.Intrinsic

