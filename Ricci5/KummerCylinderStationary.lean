import Ricci5.KummerCylinderJetOps

/-! # The uniform jet norm for a single classical Hölder field -/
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

theorem stable_tick (l : Filter I) (a : Half T α F z) :
    TimeControl l T α (fun _ => F) z := by
  obtain ⟨D,d,M,h,g⟩ := a
  exact ⟨_,d,_,h,Eventually.of_forall fun _ => g⟩

theorem stationary (l : Filter I) (q : Second T α F z) :
    Envelope l T α (fun _ => F) z := by
  have m := joint_snd (l:=l) |>.eventually q.smooth
  have a := constant l q.value.zero
  have b := constant l q.time
  have c (i) := stable_tick l (q.space i).half
  have d (i j) := constant l ((q.space i).one j)
  have r := (eventually_gt_atTop (0:ℝ)).and ((joint_cell m).and (a.cell.and
    (b.cell.and ((eventually_all.mpr fun i => (c i).cell).and (eventually_all.mpr fun i =>
      eventually_all.mpr fun j => (d i j).cell)))))
  obtain ⟨R,h,w,j,t,s,e⟩ := r.exists
  refine ⟨_,cell_mem h,_,h.le,?_⟩
  filter_upwards [w,j,t,eventually_all.mpr s,
    eventually_all.mpr (fun i => eventually_all.mpr (e i))] with n u v y p g
  refine ⟨u,?_,?_,?_⟩
  · intro w e
    rcases e.eq_or_lt with q|q
    · rcases word_two q with rfl|⟨i,j,rfl⟩
      · exact y.1
      exact (g j i).1
    rcases word_one (w:=w) (by omega) with rfl|⟨i,rfl⟩
    · exact v.1
    exact (p i).1
  · intro w e
    rcases word_two e with rfl|⟨i,j,rfl⟩
    · exact y.2
    exact (g j i).2
  intro w e
  rcases word_one (w:=w) (by omega) with rfl|⟨i,rfl⟩
  · simp at e
  exact (p i).2

end Ricci5.Cylinder
