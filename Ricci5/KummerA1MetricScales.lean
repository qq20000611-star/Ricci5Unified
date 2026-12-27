import Ricci5.KummerA1Tangential

/-! # Quadratic diagonal and improved mixed estimates for g and its inverse -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}
variable {W B : VF Ix} {b c : Ix}


def metricError (G : MF Ix) (b c : Ix) : Scalar := G b c - fun _ => if b=c then 1 else 0

structure MetricScales (D : Set Y) (a : ℝ) (G : MF Ix) : Prop where
  quadratic : ∀ b c, Scales D a 2 2 (metricError G b c)
  mixed : ∀ i : N, Scales D a 2 (2+a) (G 0 i.succ)
  mixed' : ∀ i : N, Scales D a 2 (2+a) (G i.succ 0)

theorem AxisFlat.error (h : AxisFlat (cyl S T R) G) (r : SM (cyl S T R) G) (b c : Ix) :
    Flat (cyl S T R) (metricError G b c) := by
  refine ⟨fun z e => sub_eq_zero.mpr (h.entry e _ _),fun i z e => ?_⟩
  have v := (r b c).psub (Smooth.const _ (if b=c then 1 else 0)) (some i) (axis_in e)
  rw [Pi.sub_apply,pd_constant,sub_zero] at v
  exact v.trans (h.dx e _ _ _)

theorem AxisFlat.off_diagonal (h : AxisFlat (cyl S T R) G) (l : b ≠ c) :
    Flat (cyl S T R) (G b c) :=
  ⟨fun _ e => (h.entry e _ _).trans (ite_eq_right l),fun _ _ e => h.dx e _ _ _⟩

theorem AxisFlat.estimates (h : AxisFlat (cyl S T R) G) (p : Fraction a)
    (r : RM (cyl S T R) a 2 G) (m : Isometric (cyl S T R) G) :
    MetricScales (cyl S T R) a G := by
  refine ⟨fun i j => (h.error (fun i j => (r i j).smooth) i j).quadratic p
    ((r i j).sub (Reg.const _ _ _ _)),fun i => ?_,fun i => ?_⟩
  · apply (h.off_diagonal (Fin.succ_ne_zero i).symm).odd p (r _ _)
    simpa [reflectSign] using m 0 i.succ
  apply (h.off_diagonal (Fin.succ_ne_zero i)).odd p (r _ _)
  simpa [reflectSign] using m i.succ 0

theorem RegularChart.direct (h : RegularChart S T R L a G Z A φ) (p : Fraction a) :
    MetricScales (cyl S T L) a (pulled G φ) :=
  (h.flat p).estimates p h.metric.reg h.metric.iso

theorem RegularChart.dual (h : RegularChart S T R L a G Z A φ) (p : Fraction a) :
    MetricScales (cyl S T L) a (mi (pulled G φ)) :=
  ((h.flat p).inverse h.metric.toMetricData).estimates p h.metric.toMetricData.inverse
    (h.metric.iso.inv h.metric.toMetricData)

theorem RegularChart.christoffel (h : RegularChart S T R L a G Z A φ)
    (p : Fraction a) (i j l : Ix) :
    Loc1 (cyl S T L) a 1 (gamma (pulled G φ) i j l) :=
  Vanish.first (fun _ e => (h.flat p).conn_zero e _ _ _) p
    (h.metric.toMetricData.connection _ _ _)

end Ricci5.Kummer.AxisChart
