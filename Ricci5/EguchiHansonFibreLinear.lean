import Ricci5.EguchiHansonSquareLinear
import Ricci5.EguchiHansonFibrePair

/-! Closure of the geometric L² graph under linear combinations. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
variable {ha : 0<a} {v w u b : Fibre ha} {F G : Fin 3 → Field}

theorem fibreEntries_nil (ha : 0<a) :
    ∀ᵐ y ∂metricEndVolume a a, fibreEntries (0 : Fibre ha) y=0 := by
  have m : ∀ᵐ x ∂chartVol ha, (0 : Fibre ha) x=0 := Lp.coeFn_zero Columns 2 (chartVol ha)
  filter_upwards [ae_of_ae_map (toOpen_meas ha).aemeasurable m] with y h
  rw [fibreEntries,h,adaptedEntries,show entries 0=0 by ext i j; simp [entries],Matrix.mul_zero,Matrix.zero_mul]

theorem fibreEntries_lin (v u : Fibre ha) (d e : ℝ) :
    ∀ᵐ y ∂metricEndVolume a a, fibreEntries (d • v+e • u) y=
      d • fibreEntries v y+e • fibreEntries u y := by
  have m : ∀ᵐ x ∂chartVol ha, (d • v+e • u : Fibre ha) x=d • v x+e • u x := by
    filter_upwards [Lp.coeFn_add (d • v) (e • u),Lp.coeFn_smul d v,Lp.coeFn_smul e u] with x f g h
    rw [f,Pi.add_apply,g,h]
    rfl
  filter_upwards [ae_of_ae_map (toOpen_meas ha).aemeasurable m] with y h
  simp only [fibreEntries,h,adaptedEntries,entries_add,entries_smul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul]

theorem rightSum_lin (d e : ℝ) (F G : Fin 3 → Field) :
    rightSum tensorAxis (fun i => combine d e (F i) (G i))=
      combine d e (rightSum tensorAxis F) (rightSum tensorAxis G) := by
  funext x
  simp only [rightSum,combine,Pi.add_apply,Pi.smul_apply,Matrix.mul_add,Matrix.mul_smul,
    Finset.sum_add_distrib,Finset.smul_sum]

namespace FibreGraph

theorem nil (ha : 0<a) : FibreGraph (0 : Fibre ha) 0 0 := by
  have z : rightSum tensorAxis 0=0 := by funext x; simp [rightSum]
  refine ⟨fun _ => nil_square a,?_,?_⟩
  · rw [z]; exact fibreEntries_nil ha
  · simp only [z,lich_nil]; exact fibreEntries_nil ha

theorem full_c2 (r : FibreGraph v w F) {y : EulerShell} (m : y∈regularBox a) :
    C2 (rightSum tensorAxis F) (coords y) := by
  intro k l
  simp only [rightSum,Matrix.sum_apply,Matrix.mul_apply]
  exact ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ => contDiffAt_const.mul (r.c2 i m j l)))

theorem lin (r : FibreGraph v w F) (s : FibreGraph u b G) (d e : ℝ) :
    FibreGraph (d • v+e • u) (d • w+e • b) (fun i => combine d e (F i) (G i)) := by
  refine ⟨fun i => lin_square ha (r.regular i) (s.regular i) d e,?_,?_⟩
  · filter_upwards [r.source,s.source,fibreEntries_lin v u d e] with y f g E
    rw [E,f,g,rightSum_lin]
    rfl
  · filter_upwards [r.target,s.target,fibreEntries_lin w b d e,ae_box ha] with y f g E m
    rw [E,f,g,rightSum_lin,lich_combine ha (coords_chart m) d e (r.full_c2 m) (s.full_c2 m)]

end FibreGraph

end Ricci5.EguchiHanson.Link
