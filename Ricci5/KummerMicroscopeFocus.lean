import Ricci5.KummerCapLensScope

/-! # Axial scales in space-time coordinates of a truncated solution -/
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

structure Focus (i : Stage L) where
  t : ℝ
  u : ℝ
  time : t ∈ Icc 0 i.T

namespace Focus
variable (a : Focus i)

def pin : Point := (L.b+a.t,a.u)
def spin := i.path a.t (Circle.exp a.u)
def mass := Mark.scale a.spin
def size := L.ρ a.pin
def extent := L.L a.pin
def face := Horizon.face a.spin

theorem active : a.t ∈ Ico 0 (duration L) := ⟨a.time.1,a.time.2.trans_lt i.bound⟩
theorem mem : a.pin ∈ L.domain := Reading.clock a.active _
theorem band : Mark.Band a.spin := i.valid.ready.band _ _
theorem positive : 0 < a.mass := a.band.scale_pos
theorem opened : 256*a.mass < AxialFamily.patch := i.aperture _ _
theorem small : a.mass < 1 := CapLens.tiny a.opened.le
theorem direction : a.face ∈ Mark.directions := i.directions_of _ _
theorem pos : 0 < a.size := Setup.pos a.mem
theorem long : 0 < a.extent := Setup.length a.mem
theorem short : 2*a.extent ≤ 1 := Setup.short a.mem
theorem less : a.extent ≤ a.size := Setup.length_le a.mem
theorem length : a.extent = L.r*a.size^2 := Setup.length_eq a.mem
theorem cap : a.size ≤ 3 := Setup.bound a.mem

theorem eval : a.spin = L.period i.l i.H a.pin := by
  change AxialFamily.family L i.T i.l i.H a.t (Circle.exp a.u) = _
  rw [at_angle i.cut i.phase,stamp_on _ a.time]; rfl

theorem mass_eq : a.mass = L.actual i.l i.H a.pin := by rw [mass,a.eval]; rfl

theorem square : a.mass^2 = magnitude a.spin := by
  rw [a.mass_eq,Setup.actual_sq,a.eval]

theorem comparable : L.ref i.l a.pin / 2 ≤ a.mass ∧ a.mass ≤ 2 * L.ref i.l a.pin := by
  rw [a.mass_eq]
  exact Setup.comparable a.mem i.small i.phase

theorem base_sq : a.size^2 = q L.z a.u ^ 2 + (duration L - a.t) :=
  Reading.base_sq a.active (ProductAtlas.flat (0,a.u))

theorem last : i.last ≤ a.size := by
  apply le_of_sq_le_sq _ a.pos.le
  rw [i.squared,a.base_sq]
  linarith [a.time.2,sq_nonneg (q L.z a.u)]

end Focus

end Ricci5.Microscope
