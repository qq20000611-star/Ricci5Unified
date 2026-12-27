import Ricci5.KummerB3Topological
import Ricci5.KummerB3Testing
import Ricci5.KummerB3Component

/-! # The scalar coordinate and the class of the negative test form -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X] {m : Marking μ H ι κ}


namespace Marking
variable (m : Marking μ H ι κ) (β : κ → ℝ)

def negativeClass := ∑ j, β j • m.k j
def correctedClass := m.negativeClass β - ∑ i, component i β m.p • m.e i
def negativeRep := ∑ j, β j • m.B j

omit [DecidableEq ι] [DecidableEq κ] in
theorem corrected_eq : m.correctedClass β = ∑ j, β j • row m.k m.e m.pᵀ j := by
  simp only [correctedClass,negativeClass,component,Graph.row,transpose_apply,smul_sub,
    Finset.sum_sub_distrib,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=ι))]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem negative_value : m.F.val (m.negativeRep β) =ᵐ[μ] m.negativeSum β := by
  have add (u v) : m.F.val (u+v) =ᵐ[μ] fun x => m.F.val u x + m.F.val v x := by
    filter_upwards [m.F.sub (u+v) v] with x h
    rw [add_sub_cancel_right] at h
    exact (eq_add_of_sub_eq h.symm)
  have n (s : Finset κ) : m.F.val (∑ j ∈ s, β j • m.B j) =ᵐ[μ]
      fun x => ∑ j ∈ s, β j • quaternionMatrix ((m.minus j).b x) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [m.F.sub 0 0] with x h
      simpa only [sub_self] using h
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      filter_upwards [add (β j • m.B j) (∑ l ∈ s, β l • m.B l),m.F.smul (β j) (m.B j),
        m.negative j,ih] with x h g u r
      rw [h,g,u,r]
  exact n Finset.univ

end Marking

namespace Cohomology
variable (q : Cohomology m) (i : ι) (β : κ → ℝ)

theorem coordinate (u : Matrix ι κ ℝ) :
    ⟪q.L (m.negativeClass β),row m.e m.k u i⟫ = component i β u := by
  rw [q.cup.symmetric,real_inner_comm,Marking.negativeClass,inner_sum]
  simp only [real_inner_smul_right,q.signature.positive.second,component]

include q in
theorem integral :
    (∫ x, wedge (m.F.val (m.negativeClass β) x) (m.F.val (m.A i) x) ∂μ) =
      component i β m.p := by
  rw [← q.star.cup]
  have t : q.L (m.negativeClass β) ∈ (m.F.exacts m.D)ᗮ := by
    rw [Marking.negativeClass,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (q.basis.closedK j)
  rw [against_class t (q.plus i),q.coordinate]

include q in
theorem harmonic_negative :
    represents (m.F.exacts m.D) 1 (m.correctedClass β) (m.negativeRep β) := by
  rw [m.corrected_eq,Marking.negativeRep]
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← smul_sub]
    exact Submodule.smul_mem _ _ (q.minus j)
  rw [map_sum]
  exact Submodule.sum_mem _ fun j _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (q.reference.negative.harmonic j).2

theorem anti : q.L (m.negativeRep β) = -m.negativeRep β := by
  rw [← neg_neg (q.L _),← _root_.neg_apply,Marking.negativeRep,map_sum]
  simp_rw [map_smul,fun j => q.star.negative (a:=(m.minus j).b) (m.negative j)]
end Cohomology

end Ricci5.Kummer.Projection.Tensor

