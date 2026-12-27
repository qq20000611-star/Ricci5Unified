import Ricci5.KummerCompensateDefect

/-! # Superposition of sequences with a differentiated source -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Compensate

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {f g : ℝ → Field} {A B' L : Field}

namespace Defect

theorem zero :
    Defect T α q i (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) z := by
  have e (l : Ix) : ds l (fun _ => 0) = (fun _ => 0) := by
    funext y
    simp [ds,show slice (fun _ => 0) y.1 = (fun _ => 0) from rfl]
  refine ⟨First.const 0,Local.const 0,Local.const 0,
    Eventually.of_forall fun _ => ⟨Smooth.const 0,continuousWithinAt_const⟩,
    Converges.const _,fun j => ?_,?_⟩
  · simp only [e]; exact Converges.const 0
  · apply (Converges.const 0).congr _ rfl
    filter_upwards with p
    simp [Coeff.principal,rate,diff,e]

theorem add (a : Defect T α q i f F G H z) (b : Defect T α q i g A B' L z)
    (p : 0 < T) (m : z ∈ slab T) :
    Defect T α q i (f+g) (F+A) (G+B') (H+L) z := by
  refine ⟨a.first.add b.first,a.rough.add b.rough,a.rest.add b.rest,
    ?_,a.value.add b.value,fun j => ?_,?_⟩
  · filter_upwards [a.smooth,b.smooth] with y u v using ⟨u.1.add v.1,u.2.add v.2⟩
  · refine ((a.space j).add (b.space j)).congr ?_
      (dx_add (a.first.near.self_of_nhdsWithin m) (b.first.near.self_of_nhdsWithin m) j).symm
    filter_upwards [a.smooth,b.smooth] with y u v using (u.1.ds_add v.1 j).symm
  apply (a.equation.add b.equation).congr _ rfl
  filter_upwards [a.smooth,b.smooth,joint_snd.eventually self_mem_nhdsWithin] with y u v e
  simp only [Pi.add_apply,Pi.sub_apply,q.principal_add u.1 v.1 p e,diff]
  ring

theorem total {I : Type*} [Fintype I] {f : I → ℝ → Field} {F G H : I → Field}
    (a : ∀ d, Defect T α q i (f d) (F d) (G d) (H d) z)
    (p : 0 < T) (m : z ∈ slab T) :
    Defect T α q i (fun s y => ∑ d, f d s y) (fun y => ∑ d, F d y)
      (fun y => ∑ d, G d y) (fun y => ∑ d, H d y) z := by
  classical
  have h (S : Finset I) :
      Defect T α q i (fun s y => ∑ d ∈ S, f d s y) (fun y => ∑ d ∈ S, F d y)
        (fun y => ∑ d ∈ S, G d y) (fun y => ∑ d ∈ S, H d y) z := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact zero
    | insert d S e ih => simp only [Finset.sum_insert e]; exact (a d).add ih p m
  exact h _

end Defect

end Ricci5.Compensate
