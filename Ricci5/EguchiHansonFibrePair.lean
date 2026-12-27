import Ricci5.EguchiHansonSquarePair
import Ricci5.EguchiHansonChartVolume
import Ricci5.EguchiHansonAdaptedInner

/-! Here v,w are actual L² tensor classes. The graph relates them using
the single geometric tensor equation on the regular Euler chart. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
variable {ha : 0<a} {v w u b : Fibre ha} {F G : Fin 3 → Field}

def fibreEntries (v : Fibre ha) (y : EulerShell) :=
  adaptedEntries y.2.2.2 (v (toOpen ha y))

structure FibreGraph (v w : Fibre ha) (F : Fin 3 → Field) : Prop where
  regular : ∀ i, SquareField a (F i)
  source : ∀ᵐ y ∂metricEndVolume a a, fibreEntries v y=rightSum tensorAxis F (coords y)
  target : ∀ᵐ y ∂metricEndVolume a a, fibreEntries w y=
    tensorLichnerowicz a (rightSum tensorAxis F) (coords y)

namespace FibreGraph

theorem c2 (r : FibreGraph v w F) (i) {y : EulerShell} (m : y∈regularBox a) :
    C2 (F i) (coords y) := (r.regular i).normal.some.tensor.c2 m

theorem pairing (r : FibreGraph v w F) (s : FibreGraph u b G) :
    ⟪v,b⟫=∑ i, ∫ y, operatorPair a (F i) (G i) y ∂metricEndVolume a a := by
  rw [metric_inner ha,←integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [ae_box ha,r.source,s.target] with y m f g
    change ⟪v (toOpen ha y),b (toOpen ha y)⟫=_
    rw [←adapted_inner (y.2.2.2)]
    change contract (fibreEntries v y) (fibreEntries b y)=_
    rw [f,g,lich_rightSum ha (coords_chart m) (fun j => s.c2 j m)]
    exact axes_sum (A:=fun i => F i (coords y))
      (B:=fun i => tensorLichnerowicz a (G i) (coords y))
      (fun i => ((r.regular i).left y m).self_of_nhds)
      (fun i => lich_left a ((s.regular i).left y m))
  · exact fun i _ => (r.regular i).op (s.regular i)

theorem symmetric (r : FibreGraph v w F) (s : FibreGraph u b G) : ⟪v,b⟫=⟪w,u⟫ := by
  rw [real_inner_comm u w,r.pairing s,s.pairing r]
  exact Finset.sum_congr rfl (fun i _ => (r.regular i).symmetric (s.regular i) ha)

theorem dissipative (r : FibreGraph v w F) : ⟪v,w⟫≤0 := by
  rw [r.pairing r]
  exact Finset.sum_nonpos (fun i _ => (r.regular i).dissipative ha)

end FibreGraph

end Ricci5.EguchiHanson.Link
