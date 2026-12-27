import Ricci5.KummerB3SixBasis
import Ricci5.KummerB3Presentation

/-! # The unit-volume model for the constant two-form sector -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator
open Graph
namespace TwoForms.Example

def μ : Measure Unit := Measure.dirac ()
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance
abbrev H := Space μ
def F := model μ
def put : Fibre →L[ℝ] H := Lp.constL 2 μ ℝ
def e (i : Idx) := put (pos i)
def k (j : Idx) := put (neg j)

theorem at_unit {Y : Type*} {f g : Unit → Y} (h : f =ᵐ[μ] g) : f () = g () := by
  obtain ⟨⟨⟩,e⟩ := h.exists
  exact e

theorem put_apply (v : Fibre) : put v () = v :=
  at_unit (Lp.coeFn_const 2 μ v)

theorem values (v : Fibre) : F.val (put v) () = unpack v := by
  rw [F,val_model,put_apply]

theorem onto (u : H) : put (u ()) = u := by
  apply Lp.ext
  exact Eventually.of_forall fun ⟨⟩ => put_apply _

theorem pair (v w : Fibre) : ⟪put v,put w⟫ = ⟪v,w⟫ := by
  rw [F.eval]
  change (∫ x, Ricci5.PeriodMoments.PeriodForm.pair (F.val (put v) x) (F.val (put w) x) ∂Measure.dirac ()) = _
  rw [integral_dirac,values,values,duality]

theorem independent (i j : Idx) :
    ⟪e i,e j⟫ = (if i=j then 1 else 0) ∧
    ⟪k i,k j⟫ = (if i=j then 1 else 0) ∧ ⟪e i,k j⟫ = 0 := by
  simp only [e,k,pair]
  exact orthogonal i j

theorem complete (u : H) : ∃ a b : Idx → ℝ,
    u = (∑ i, a i • e i) + ∑ i, b i • k i := by
  obtain ⟨a,b,t⟩ := spans (u ())
  refine ⟨a,b,?_⟩
  have w := congrArg put t
  simpa only [map_add,map_sum,map_smul,onto,e,k] using w

end TwoForms.Example
end Ricci5.Kummer.Projection.Tensor

