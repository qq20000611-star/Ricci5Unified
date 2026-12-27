import Ricci5.KummerCylinderScaleWindow

/-! # Reassembling scale-independent jet controls into a full parabolic norm -/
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

theorem JetBound.uniform (a : JetBound l T α f z) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ i in l, (∀ y ∈ cell T z r, Smooth T (f i) y) ∧
      Whole (cell T z r) (tower T (f i)) 2 α r := by
  filter_upwards [joint_cell a.smooth,a.lower.value.cell,a.time.cell,
    eventually_all.mpr (fun i => (a.partials i).time.cell),
    eventually_all.mpr (fun i => eventually_all.mpr fun j => ((a.partials i).first j).cell)]
    with r g v t m u
  filter_upwards [g,v,t,eventually_all.mpr m,
    eventually_all.mpr (fun i => eventually_all.mpr (u i))] with n h a b c d
  refine ⟨h,?_,?_,?_⟩
  · intro w e
    rcases e.eq_or_lt with q|q
    · rcases word_two q with rfl|⟨i,j,rfl⟩
      · exact b.1
      exact (d j i).1
    rcases word_one (w:=w) (by omega) with rfl|⟨i,rfl⟩
    · exact a.1
    exact (c i).1
  · intro w e
    rcases word_two e with rfl|⟨i,j,rfl⟩
    · exact b.2
    exact (d j i).2
  intro w e
  rcases word_one (w:=w) (by omega) with rfl|⟨i,rfl⟩
  · simp at e
  exact (c i).2

theorem JetBound.envelope (a : JetBound l T α f z) : Envelope l T α f z := by
  obtain ⟨r,p,h⟩ := ((eventually_gt_atTop (0:ℝ)).and a.uniform).exists
  exact ⟨_,cell_mem p,r,p.le,h⟩

theorem Controlled.congr (a : Controlled l T α f z)
    (e : ∀ᶠ v in joint l T z, f v.1 v.2 = g v.1 v.2) : Controlled l T α g z := by
  obtain ⟨r,p,d,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (a.cell.and (joint_cell e))).exists
  refine ⟨_,cell_mem p,r,p.le,?_⟩
  filter_upwards [d,h] with n m q
  exact ⟨fun y b => (q y b) ▸ m.1 y b,
    fun y j x k _ u t => by rw [←q y j,←q x k]; exact m.2 j k u t⟩

end Ricci5.Cylinder
