import Ricci5.KummerA1OriginalGauge

/-! # Failure of the second parabolic degree for all allowed first jets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

open scoped Matrix
variable {F H Z : Scalar} {G : MF Ix} {A M P Q : MF N} {D : Set Y} {a d r c ε S T L : ℝ}
  {i j l : N} {b : Ix} {z y : Y} {W : VF Ix} {φ : Position}

def Admissible (D : Set Y) (G : MF Ix) (Z : Scalar) (A : MF N) (φ : Position) :=
  FirstData D G Z A ∧ FirstJet D Z A φ ∧ smoothMap D φ ∧ FullRank D φ

theorem admissible_chart (h : RegularChart S T r L a G Z A φ) :
    Admissible (cyl S T L) G Z A φ :=
  ⟨from_axes h.axes,h.jet.toFirstJet,h.jet.map,fun _ e => h.jright e⟩

def GaugeFailure (a : ℝ) (G : MF Ix) :=
  ∀ S < (0:ℝ), ∀ L > (0:ℝ), ∀ Z A φ, Admissible (cyl S 0 L) G Z A φ →
    ¬ StrongTime (cyl S 0 L) a (gauge φ)

theorem GaugeFailure.no_second (h : GaugeFailure a G) (s : S < 0) (l : 0 < L)
    (v : Admissible (cyl S 0 L) G Z A φ) :
    ¬ ∃ C, ∀ i : N, Whole (cyl S 0 L) (jet (gauge φ i.succ)) 2 a C := by
  rintro ⟨C,m⟩
  exact h S s L l Z A φ v (strong_of_whole m)

theorem skew_failure (p : Fraction a) (u : 0 < ε) : GaugeFailure a (skewMetric a ε) := by
  rintro S s L l Z A φ ⟨d,j,m,r⟩ f
  have t := j.gauge_jet m (gauge_velocity r) (velocity_smooth m r)
    (fun _ e => (d.unit e).trans_ne one_ne_zero) (fun _ e => d.metric.frame_left e)
  obtain ⟨C,c,h⟩ := d.exact_rate p u l
  exact no_tick p s l c h (gap_tick t f)

theorem gauge_counterexample (p : Fraction a) :
    ∃ G, Invariant unitCyl a 3 G ∧ AxisCharts (-1) 0 1 a G ∧ GaugeFailure a G := by
  obtain ⟨ε,u,g⟩ := skew_exists p
  exact ⟨_,g,g.coordinates p zero_lt_one,skew_failure p u⟩

end Sharp

end Ricci5.Kummer.AxisChart
