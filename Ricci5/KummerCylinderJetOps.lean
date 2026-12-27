import Ricci5.KummerCylinderFirstOps

/-! # Uniform parabolic two-jets form an algebra up to the time faces -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

namespace JetBound

theorem const (c : ℝ) : JetBound l T α (fun _ _ => c) z := by
  refine ⟨Eventually.of_forall fun _ => Smooth.const c,FirstBound.const _,fun i => ?_,?_⟩
  · apply (FirstBound.const 0).congr
    filter_upwards with v
    simp [ds,show slice (fun _ => c) v.2.1 = (fun _ => c) from rfl]
  apply (Controlled.const 0).congr
  filter_upwards with v
  simp [rate]

variable (a : JetBound l T α f z) (b : JetBound l T α g z)
include a b

theorem add (p : 0 < T) : JetBound l T α (fun n y => f n y+g n y) z := by
  refine ⟨?_,a.lower.add b.lower,fun i => ?_,?_⟩
  · filter_upwards [a.smooth,b.smooth] with v q h using q.add h
  · apply ((a.partials i).add (b.partials i)).congr
    filter_upwards [a.smooth,b.smooth] with v q h using (q.ds_add h i).symm
  apply (a.time.add b.time).congr
  filter_upwards [a.smooth,b.smooth,joint_snd.eventually self_mem_nhdsWithin]
    with v q h m using (q.rate_add h p m).symm

theorem mul (p : 0 < T) (k : Fraction α) :
    JetBound l T α (fun n y => f n y*g n y) z := by
  refine ⟨?_,a.lower.mul b.lower k,fun i => ?_,?_⟩
  · filter_upwards [a.smooth,b.smooth] with v q h using q.mul h
  · apply (((a.partials i).mul b.lower k).add (a.lower.mul (b.partials i) k)).congr
    filter_upwards [a.smooth,b.smooth] with v q h using (q.ds_mul h i).symm
  apply ((a.time.mul (b.lower.value.drop k.pos k.lt.le)).add
    ((a.lower.value.drop k.pos k.lt.le).mul b.time)).congr
  filter_upwards [a.smooth,b.smooth,joint_snd.eventually self_mem_nhdsWithin]
    with v q h m using (q.rate_mul h p m).symm

omit a b

theorem total {J : Type*} [Fintype J] {u : J → I → Field}
    (p : 0 < T) (h : ∀ j, JetBound l T α (u j) z) :
    JetBound l T α (fun n y => ∑ j, u j n y) z := by
  classical
  suffices ∀ s : Finset J, JetBound l T α (fun n y => ∑ j ∈ s, u j n y) z from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s h₀ ih => simp only [Finset.sum_insert h₀]; exact (h i).add ih p

end JetBound

end Ricci5.Cylinder
