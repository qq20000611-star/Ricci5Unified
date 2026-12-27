import Ricci5.EguchiHansonFibreOperator

/-! Explicit projection of a trace-free field and of its covariant jets.
The normal lifts only concern the original field. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}

variable {T : Field} {y : EulerShell}

def inTensorBlock (A : Mat4) : Prop :=
  ∃ M : Fin 3 → Mat4, (∀ j, LeftForm (M j)) ∧ A=∑ j,rightQuaternion (tensorAxis j)*M j

def projected (T : Field) (i : Fin 3) : Field := fun p => component i (T p)

theorem projected_left (T : Field) (i) (p) : LeftForm (projected T i p) :=
  ⟨_,rfl⟩

structure BlockField (a : ℝ) (T : Field) where
  normal : NormalTensor a T
  block : ∀ y∈regularBox a, inTensorBlock (T (coords y))

namespace BlockField

theorem split (r : BlockField a T) (m : y∈regularBox a) :
    T (coords y)=rightSum tensorAxis (projected T) (coords y) := by
  obtain ⟨M,l,e⟩ := r.block y m
  simp only [rightSum,projected,e,project_sum M l]

theorem near (r : BlockField a T) (m : y∈regularBox a) :
    T=ᶠ[𝓝 (coords y)]rightSum tensorAxis (projected T) := by
  have c : Continuous euler := by unfold euler; fun_prop
  have e : euler (coords y)∈regularBox a := m
  filter_upwards [c.continuousAt.eventually ((open_box a).mem_nhds e)] with z mz
  have u : coords (euler z)=z := by funext i; fin_cases i <;> rfl
  simpa only [u] using r.split mz

def lift (r : BlockField a T) (i : Fin 3) : NormalMatrix a (projected T i) 2 :=
  r.normal.tensor.project i _ (fun _ _ => rfl)

theorem nabla (r : BlockField a T) (ha : 0<a) (m : y∈regularBox a) (k) :
    frameNabla a T k (coords y)=
      ∑ i,rightQuaternion (tensorAxis i)*frameNabla a (projected T i) k (coords y) := by
  let J (j) (p) := rightQuaternion (tensorAxis j)*projected T j p
  have D (j) : FD (J j) (coords y) :=
    matProd_diff (A:=fun _ => rightQuaternion (tensorAxis j)) (fun _ _ => differentiableAt_const _)
      (FD_of_C2 ((r.lift j).c2 m))
  rw [frameNabla_germ a (r.near m)]
  change frameNabla a (fun p => ∑ j, J j p) k (coords y)=_
  rw [nabla_sum ha (coords_chart m) D]
  exact Finset.sum_congr rfl fun j _ => nabla_right ha (coords_chart m)
    (FD_of_C2 ((r.lift j).c2 m)) _ _

def regular (r : BlockField a T) (ha : 0<a) (i) : NormalTensor a (projected T i) where
  tensor := r.lift i
  covariant k := (r.normal.covariant k).project i _ (by
    intro y m
    rw [r.nabla ha m]
    exact project_sum (fun j => frameNabla a (projected T j) k (coords y))
      (fun j => LeftForm.nabla a (Eventually.of_forall (projected_left T j)) k) i)

theorem lich (r : BlockField a T) (ha : 0<a) (m : y∈regularBox a) :
    tensorLichnerowicz a T (coords y)=
      ∑ i, rightQuaternion (tensorAxis i)*tensorLichnerowicz a (projected T i) (coords y) := by
  rw [lich_germ a (r.near m),lich_rightSum ha (coords_chart m) (fun i => (r.lift i).c2 m)]

end BlockField

end Ricci5.EguchiHanson.Link
