import Ricci5.EguchiHansonTensorSuperposition
import Ricci5.EguchiHansonRotatingFactor
import Ricci5.EguchiHansonSplitTensor
import Ricci5.EguchiHansonKernelPeriod

/-! Start with the single full tensor equation in the adapted frame.
Split it by parallel right multiplication and linear independence,
then use the three periods to identify the kernel element. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms
variable {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}

def euler (p : Space4) : EulerShell := (p 0,p 1,p 2,p 3)
def chartTensor (a : ℝ) (Q : Fin 3 → Coeff) (p : Space4) :=
  inAdaptedFrame Q (pull a (euler p))

theorem chartTensor_eq (ha : 0<a) (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    {p : Space4} (m : euler p∈regularBox a) :
    chartTensor a Q p=rightSum tensorAxis (fun i => representative a (Q i)) p := by
  rw [chartTensor,inAdaptedFrame,adapted_sum,rightSum]
  exact Finset.sum_congr rfl (fun i _ => factor_mode (p 3) i ((h i).imag _ (pull_inside ha m)))

theorem lich_germ {p : Space4} {K H : Field} (a : ℝ) (e : K=ᶠ[𝓝 p]H) :
    tensorLichnerowicz a K p=tensorLichnerowicz a H p := by
  have d (i) : frameNabla a K i=ᶠ[𝓝 p]frameNabla a H i :=
    (eventually_eventually_nhds.mpr e).mono (fun _ r => frameNabla_germ a r i)
  unfold tensorLichnerowicz frameRoughLaplacian
  rw [e.eq_of_nhds]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frameNabla_germ a (d i)]
  simp_rw [frameNabla_germ a e]

structure TensorRegularity (a : ℝ) (Q : Fin 3 → Coeff) : Prop where
  smooth : ∀ i, ∀ y∈regularBox a, C2 (representative a (Q i)) (coords y)
  traces : ∀ i n, BoxTrace a (boxFlux a (testFlux a (representative a (Q i)) n))
  gradient : ∀ i n k, IntegrableOn (boxGrad a (testFlux a (representative a (Q i)) n) k) (regularBox a)

theorem TensorRegularity.split (r : TensorRegularity a Q) (ha : 0<a)
    (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    (eq : ∀ y∈regularBox a, tensorLichnerowicz a (chartTensor a Q) (coords y)=0)
    (i : Fin 3) : StationaryRep a (Q i) := by
  refine ⟨r.smooth i,?_,r.traces i,r.gradient i⟩
  intro y m
  have c : Continuous euler := by unfold euler; fun_prop
  have g : chartTensor a Q=ᶠ[𝓝 (coords y)]rightSum tensorAxis (fun i => representative a (Q i)) := by
    have e : euler (coords y)∈regularBox a := m
    filter_upwards [c.continuousAt.eventually ((open_box a).mem_nhds e)] with p mp
    exact chartTensor_eq ha h mp
  have t := eq y m
  rw [lich_germ a g,lich_rightSum ha (coords_chart m)
    (B:=fun i => representative a (Q i)) (fun j => r.smooth j y m)] at t
  exact right_injective (fun j => lich_left a (Eventually.of_forall (rep_left a (Q j)))) t i

theorem stationary_tensor (ha : 0<a) (r : TensorRegularity a Q)
    (h : ∀ i, CompactPair a (Q i) (U i) (B i))
    (eq : ∀ y∈regularBox a, tensorLichnerowicz a (chartTensor a Q) (coords y)=0) :
    (∀ x∈inside, inAdaptedFrame Q x=tensorMode a (periodVector B) (point a x.1 x.2)) ∧
    (∀ y∈chart a, tensorLichnerowicz a (tensorMode a (periodVector B)) y=0) :=
  stationary_representatives ha (r.split ha h eq) h

end Ricci5.EguchiHanson.Link
