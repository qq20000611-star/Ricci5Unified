import Ricci5.KummerB3ConstantSpace
import Ricci5.KummerB3Topological

/-! # The graph of the constant self-dual plane at the identity metric -/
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

def L : End H := (star_exists μ).choose
theorem star_eq : StarOn F L := (star_exists μ).choose_spec

theorem self (i : Idx) : L (e i) = e i := by
  apply F.ext_ae
  refine (star_eq _).trans (Eventually.of_forall fun ⟨⟩ => ?_)
  change hodge (F.val (e i) ()) = _
  rw [e,values,plus]

theorem anti (i : Idx) : L (k i) = -k i := by
  apply F.ext_ae
  have r : F.val (-k i) =ᵐ[μ] fun x => -F.val (k i) x := by
    simpa only [neg_one_smul] using F.smul (-1) (k i)
  refine (star_eq _).trans (EventuallyEq.trans (Eventually.of_forall fun ⟨⟩ => ?_) r.symm)
  change hodge (F.val (k i) ()) = -F.val (k i) ()
  rw [k,values,minus]

theorem orth (v : H) : v ∈ (⊥ : Submodule ℝ H)ᗮ := by
  rw [Submodule.mem_orthogonal]
  simp

theorem cup : Cup ⊥ L :=
  ⟨star_eq.symmetric,star_eq.square,fun _ _ => orth _⟩

theorem classes : Classes ⊥ L e k := by
  refine ⟨fun _ => orth _,fun _ => orth _,?_,?_,?_,?_⟩
  · intro i j
    rw [self]
    exact (independent i j).1
  · intro i j
    rw [anti,inner_neg_left,(independent i j).2.1]
    split <;> simp
  · intro i j
    rw [self]
    exact (independent i j).2.2
  intro v _
  obtain ⟨a,b,h⟩ := complete v
  exact ⟨a,b,by rw [h,sub_self]; exact zero_mem _⟩

theorem basis : Signature ⊥ L e k := classes.signature cup

theorem base : Frame ⊥ e k 1 0 e k := by
  refine ⟨by simp,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i
    exact ⟨by simp [Graph.row],orth _⟩
  · intro i j
    exact (independent i j).1
  · intro i j
    exact (independent i j).2.2
  · intro i
    exact ⟨by simp [Graph.row],orth _⟩
  · intro i j
    exact (independent i j).2.1
  · intro i j
    exact (real_inner_comm _ _).trans (independent j i).2.2

end TwoForms.Example
end Ricci5.Kummer.Projection.Tensor

