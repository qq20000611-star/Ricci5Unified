import Ricci5.KummerMicroscopeFocus

/-! # Two-sided slow variation of phase and geometric scales -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Microscope

open Kummer Kummer.AxisHeat Kummer.Main Kummer.Terminal Terminal.Mirror
open Panel
open AxialFamily (stamp at_angle stamp_on)
open Outside (duration duration_pos)
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
open AtlasHeat
variable [FlatShape] {L : Setup} {i : Stage L} {r R s t u v c h : ℝ}
  {x : E} {z y : Y} {p : Ultrafilter ℕ}

namespace Focus
variable (a b : Focus i)

theorem close {s : ℝ} : Close a.pin b.pin s ↔
    |b.u-a.u| ≤ s ∧ |b.t-a.t| ≤ s^2 := by
  constructor
  · intro e; exact ⟨e.space,by simpa only [pin,add_sub_add_left_eq_sub] using e.time⟩
  · exact fun e => ⟨e.1,by simpa only [pin,add_sub_add_left_eq_sub] using e.2⟩

theorem speed (k : Close a.pin b.pin h) (d : h ≤ a.extent) :
    |b.extent - a.extent| ≤ h/4 := by
  have v : |b.extent - a.extent| ≤ L.r*(5*h) :=
    scale_diff _ _ L.ap.pos k (by linarith [a.short])
  exact v.trans (by nlinarith [mul_le_mul_of_nonneg_right L.ap.tiny k.nn])

theorem comparable_extent (k : Close a.pin b.pin h) (d : h ≤ a.extent) :
    a.extent/2 ≤ b.extent ∧ b.extent ≤ 2*a.extent := by
  have q := abs_le.mp (a.speed b k d)
  constructor <;> linarith [q.1,q.2,a.long]

theorem nearby (k : Close a.pin b.pin h) (d : 2*h ≤ a.extent) :
    a.mass/8 ≤ b.mass ∧ b.mass ≤ 8*a.mass := by
  have l : h ≤ a.extent := by linarith [k.nn]
  rw [a.mass_eq,b.mass_eq]
  rcases le_total b.pin.1 a.pin.1 with e|e
  · exact Setup.physical_compare a.mem b.mem i.small i.phase (k.inc l) e
  have p := (a.comparable_extent b k l).1
  obtain ⟨f,g⟩ := Setup.physical_compare b.mem a.mem i.small i.phase
    (k.symm.inc (by change h ≤ b.extent; linarith)) e
  constructor <;> linarith

theorem full (j : Fin 3) :
    Full (cyl L.slab a.pin (2*a.extent)) (L.field i.l i.H j) L.p.α 0 a.extent (16*a.mass^2) := by
  rw [a.mass_eq]
  exact Setup.physical_full a.mem i.small i.phase _

theorem past (e : b.pin.1 ≤ a.pin.1) (k : Close a.pin b.pin a.extent) :
    b.pin ∈ cyl L.slab a.pin (2*a.extent) := by
  refine ⟨Setup.mem b.mem,k.space.trans_lt (by linarith [a.long]),sub_nonneg.mpr e,?_⟩
  have l := k.symm.time
  linarith [le_abs_self (a.pin.1-b.pin.1),sq_nonneg a.extent]

end Focus

end Ricci5.Microscope
