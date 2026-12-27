import Ricci5.KummerCylinderForm
import Ricci5.KummerCylinderRing

/-! # Algebra of the higher time Hölder seminorm -/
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

namespace TimeControl
variable {J : Type*} {u : J → I → Field}

theorem const (c : ℝ) : TimeControl l T α (fun _ _ => c) z :=
  ⟨univ,univ_mem,|c|,abs_nonneg _,Eventually.of_forall fun _ =>
    ⟨fun _ _ => le_rfl,fun _ _ _ _ _ h _ _ => by rw [sub_self,abs_zero]; positivity⟩⟩

theorem add (a : TimeControl l T α f z) (b : TimeControl l T α g z) :
    TimeControl l T α (fun n => f n + g n) z := by
  obtain ⟨r,p,d,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (a.cell.and b.cell)).exists
  refine ⟨_,cell_mem p,r+r,by positivity,?_⟩
  filter_upwards [d,h] with n m q using ⟨m.1.add q.1,m.2.add q.2⟩

theorem mul (a : TimeControl l T α f z) (b : TimeControl l T α g z) :
    TimeControl l T α (fun n => f n * g n) z := by
  obtain ⟨r,p,d,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (a.cell.and b.cell)).exists
  refine ⟨_,cell_mem p,r*r+r*r,by positivity,?_⟩
  filter_upwards [d,h] with n m q
  refine ⟨(sup_mul p.le m.1 q.1).mono (by nlinarith),?_⟩
  intro x i y j t k l u
  have A := mul_le_mul (m.1 y j) (q.2 i j k l u) (abs_nonneg _) p.le
  have B := mul_le_mul (q.1 x i) (m.2 i j k l u) (abs_nonneg _) p.le
  rw [←abs_mul] at A B
  apply (abs_sub_le _ (f n y*g n x) _).trans
  simp only [Pi.mul_apply,←mul_sub,←sub_mul]
  rw [mul_comm _ (g n x)]
  exact (add_le_add A B).trans_eq (by ring)

theorem total [Fintype J] (h : ∀ j, TimeControl l T α (u j) z) :
    TimeControl l T α (fun n y => ∑ j, u j n y) z := by
  classical
  suffices ∀ s : Finset J, TimeControl l T α (fun n y => ∑ j ∈ s, u j n y) z from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i s h₀ ih => simp only [Finset.sum_insert h₀]; exact (h i).add ih

end TimeControl

end Ricci5.Cylinder
