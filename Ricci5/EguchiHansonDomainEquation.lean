import Ricci5.EguchiHansonFirstEnergy
import Ricci5.EguchiHansonProjectedLp
import Ricci5.EguchiHansonSymmetricTrace

/-! A smooth, normal, trace-free symmetric field in metric L² whose
pointwise tensor Lichnerowicz image is represented by another L² field
belongs to the geometric operator domain. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
variable {ha : 0<a} {v w u b : Fibre ha} {F G : Fin 3 → Field}

variable {T : Field}

theorem BlockField.graph (r : BlockField a T)
    (p : ∀ᵐ y ∂metricEndVolume a a, fibreEntries v y=T (coords y))
    (q : ∀ᵐ y ∂metricEndVolume a a, fibreEntries w y=tensorLichnerowicz a T (coords y)) :
    FibreGraph v w (projected T) := by
  have f : ∀ᵐ y ∂metricEndVolume a a, fibreEntries v y=rightSum tensorAxis (projected T) (coords y) :=
    (p.and (ae_box ha)).mono fun _ h => h.1.trans (r.split h.2)
  refine ⟨fun i => ?_,f,?_⟩
  · apply square_of_action ha (r.regular ha i) (fun _ _ => Eventually.of_forall (projected_left T i))
    · refine block_mem v (fun y j => projected T j (coords y)) ?_ i
      exact f.mono fun y eq => ⟨fun j => projected_left T j _,eq⟩
    · refine block_mem w (fun y j => tensorLichnerowicz a (projected T j) (coords y)) ?_ i
      filter_upwards [q,ae_box ha] with y eq m
      exact ⟨fun j => lich_left a (Eventually.of_forall (projected_left T j)),eq.trans (r.lich ha m)⟩
  · filter_upwards [q,ae_box ha] with y eq m
    exact eq.trans (lich_germ a (r.near m))

theorem graph_of_equation (n : NormalTensor a T)
    (s : ∀ y∈regularBox a, (T (coords y))ᵀ=T (coords y))
    (t : ∀ y∈regularBox a, Matrix.trace (T (coords y))=0)
    (p : ∀ᵐ y ∂metricEndVolume a a, fibreEntries v y=T (coords y))
    (q : ∀ᵐ y ∂metricEndVolume a a, fibreEntries w y=tensorLichnerowicz a T (coords y)) :
    FibreGraph v w (projected T) :=
  BlockField.graph ⟨n,fun y m => traceFree_block (s y m) (t y m)⟩ p q

theorem domain_of_equation (n : NormalTensor a T)
    (s : ∀ y∈regularBox a, (T (coords y))ᵀ=T (coords y))
    (t : ∀ y∈regularBox a, Matrix.trace (T (coords y))=0)
    (p : ∀ᵐ y ∂metricEndVolume a a, fibreEntries v y=T (coords y))
    (q : ∀ᵐ y ∂metricEndVolume a a, fibreEntries w y=tensorLichnerowicz a T (coords y)) :
    ∃ m : v∈(tensorOperator ha).domain, (tensorOperator ha).act ⟨v,m⟩=w :=
  ⟨(graph_of_equation n s t p q).mem,(graph_of_equation n s t p q).action _⟩

end Ricci5.EguchiHanson.Link
