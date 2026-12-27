import Ricci5.KummerCylinderMatch

/-! # First-order algebra with uniform space and time control -/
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

namespace FirstBound

theorem const (c : ℝ) : FirstBound l T α (fun _ _ => c) z := by
  refine ⟨Eventually.of_forall fun _ => differentiableAt_const _,Controlled.const _,
    TimeControl.const _,fun i => ?_⟩
  apply (Controlled.const 0).congr
  filter_upwards with v
  simp [ds,show slice (fun _ => c) v.2.1 = (fun _ => c) from rfl]

variable (a : FirstBound l T α f z) (b : FirstBound l T α g z)
include a b

theorem add : FirstBound l T α (fun n y => f n y+g n y) z := by
  refine ⟨?_,a.value.add b.value,a.time.add b.time,fun i => ?_⟩
  · filter_upwards [a.spatial,b.spatial] with v q h using DifferentiableAt.add q h
  apply ((a.first i).add (b.first i)).congr
  filter_upwards [a.spatial,b.spatial] with v q h using (dx_add q h i).symm

theorem mul (k : Fraction α) : FirstBound l T α (fun n y => f n y*g n y) z := by
  refine ⟨?_,a.value.mul b.value,a.time.mul b.time,fun i => ?_⟩
  · filter_upwards [a.spatial,b.spatial] with v q h using DifferentiableAt.mul q h
  apply (((a.first i).mul (b.value.drop k.pos k.lt.le)).add
    ((a.value.drop k.pos k.lt.le).mul (b.first i))).congr
  filter_upwards [a.spatial,b.spatial] with v q h using (dx_mul q h i).symm

omit a b

theorem total {J : Type*} [Fintype J] {u : J → I → Field}
    (h : ∀ j, FirstBound l T α (u j) z) :
    FirstBound l T α (fun n y => ∑ j, u j n y) z := by
  classical
  suffices ∀ s : Finset J, FirstBound l T α (fun n y => ∑ j ∈ s, u j n y) z from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s h₀ ih => simp only [Finset.sum_insert h₀]; exact (h i).add ih

end FirstBound

end Ricci5.Cylinder
