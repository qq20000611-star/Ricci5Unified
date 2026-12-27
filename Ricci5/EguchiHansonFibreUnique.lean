import Ricci5.EguchiHansonFibrePair

/-! The graph is single-valued on L² classes. Equality on the regular
box propagates to second derivatives by locality. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
variable {ha : 0<a} {v w u b : Fibre ha} {F G : Fin 3 → Field}

theorem adapted_injective (ψ : ℝ) : Function.Injective (adaptedEntries ψ) := by
  intro A B eq
  have z : adaptedEntries ψ (A-B)=0 := by
    rw [adaptedEntries,entries_sub,Matrix.mul_sub,Matrix.sub_mul]
    exact sub_eq_zero.mpr eq
  have e := adapted_inner ψ (A-B) (A-B)
  rw [z,real_inner_self_eq_norm_sq] at e
  have zz : ‖A-B‖^2=0 := e.symm.trans (by simp [contract,colDot])
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [zz]))

theorem fibre_ext (e : fibreEntries v=ᵐ[metricEndVolume a a] fibreEntries w) : v=w := by
  apply Lp.ext
  have m : MeasurableSet {x | v x=w x} := by
    have c := ((Lp.stronglyMeasurable v).sub (Lp.stronglyMeasurable w)).norm.measurable
    simpa only [Pi.sub_apply,norm_eq_zero,sub_eq_zero] using
      measurableSet_eq_fun c (measurable_const (a:=(0 : ℝ)))
  exact (ae_map_iff (toOpen_meas ha).aemeasurable m).mpr
    (e.mono (fun y h => adapted_injective y.2.2.2 h))

namespace FibreGraph

theorem continuous_entry (r : FibreGraph v w F) (k l : Fin 4) :
    ContinuousOn (fun y => rightSum tensorAxis F (coords y) k l) (regularBox a) := by
  intro y m
  have d : DifferentiableAt ℝ (fun z => rightSum tensorAxis F z k l) (coords y) := by
    simp only [rightSum,Matrix.sum_apply]
    exact DifferentiableAt.fun_sum (fun i _ =>
      matProd_diff (A:=fun _ => rightQuaternion (tensorAxis i))
        (fun _ _ => differentiableAt_const _) (FD_of_C2 (r.c2 i m)) k l)
  exact (d.continuousAt.comp (x:=y) coords_cont.continuousAt).continuousWithinAt

theorem unique_field (r : FibreGraph v w F) (s : FibreGraph v b G)
    {y : EulerShell} (m : y∈regularBox a) :
    rightSum tensorAxis F (coords y)=rightSum tensorAxis G (coords y) := by
  funext i j
  have e : (fun z => rightSum tensorAxis F (coords z) i j) =ᵐ[volume.restrict (regularBox a)]
      (fun z => rightSum tensorAxis G (coords z) i j) := by
    filter_upwards [ae_regularBox ha le_rfl r.source,ae_regularBox ha le_rfl s.source] with z f g
    exact congrArg (fun A : Mat4 => A i j) (f.symm.trans g)
  exact Measure.eqOn_open_of_ae_eq e (open_box a) (r.continuous_entry i j)
    (s.continuous_entry i j) m

theorem unique (r : FibreGraph v w F) (s : FibreGraph v b G) : w=b := by
  apply fibre_ext
  filter_upwards [ae_box ha,r.target,s.target] with y m f g
  rw [f,g]
  apply lich_germ
  have c : Continuous euler := by unfold euler; fun_prop
  have e : euler (coords y)∈regularBox a := m
  filter_upwards [c.continuousAt.eventually ((open_box a).mem_nhds e)] with z mz
  have u : coords (euler z)=z := by funext i; fin_cases i <;> rfl
  simpa only [u] using r.unique_field s mz

end FibreGraph

end Ricci5.EguchiHanson.Link
