import Ricci5.KummerMainReference

/-! # A fixed, three-component space of physical corrections -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

abbrev Triple := Fin 3 → Jet
def budget (s : Setup) (l : ℝ) := s.d.floor / 16 * l^2
theorem budget_nn (s : Setup) (l : ℝ) : 0 ≤ s.budget l := by
  have := s.d.floor_pos
  unfold budget
  positivity

/-- The only off-strip convention is extension by zero, so the topology
of the ordinary product of real lines sees exactly the physical strip. -/
structure Entry (s : Setup) (l : ℝ) (V : Jet) : Prop where
  off : ∀ u ∉ s.slab.strip, ∀ i, V i u = 0
  deriv : Terminal.Classical s.slab V
  circ : periodic s.slab (V .v)
  even : evenOn s.slab (V .v)
  global : GlobalU s.slab V (s.budget l)
  boxes : ∀ u ∈ s.domain, Full (cyl s.slab u (s.p.κ*s.ρ u)) V s.p.α
    s.p.k (s.ρ u) (s.budget l)

def ball (s : Setup) (l : ℝ) : Set Triple := {E | ∀ i, s.Entry l (E i)}

def initial (s : Setup) (l : ℝ) : Triple := ![s.base l 0,s.base l 1,0]
def field (s : Setup) (l : ℝ) (E : Triple) : Triple := s.initial l + E
def period (s : Setup) (l : ℝ) (E : Triple) (u : Point) : Period :=
  fun i => s.field l E i .v u
def actual (s : Setup) (l : ℝ) (E : Triple) (u : Point) :=
  Real.sqrt (magnitude (s.period l E u))

theorem zero_entry (s : Setup) (l : ℝ) : s.Entry l 0 :=
  ⟨fun _ _ _ => rfl,Terminal.Classical.zero s.slab,fun _ _ _ => rfl,fun _ _ => rfl,
    (Full.zero _ _ _ _).mono zero_lt_one (s.budget_nn l),
    fun _ h => (Full.zero _ _ _ _).mono (pos h) (s.budget_nn l)⟩

theorem zero_ball (s : Setup) (l : ℝ) : (0 : Triple) ∈ s.ball l := fun _ => s.zero_entry _

variable {E : Triple} {V : Jet}

theorem budget_lt (h : u ∈ s.domain) (a : 0 < l) :
    s.budget l * s.ρ u ^ s.p.k ≤ s.ref l u^2 / 16 := by
  unfold budget
  linarith only [reference_floor h a]

theorem Entry.cost (j : s.Entry l V) (h : u ∈ s.domain) (a : 0 < l) :
    |V .v u| ≤ s.ref l u^2/16 := by
  have z := (j.boxes u h).sup .v u (cyl_self (mem h) (mul_pos s.p.aperture.1 (pos h)))
  simp only [deg,sub_zero,Real.rpow_natCast] at z
  exact z.trans (budget_lt h a)

theorem Entry.all (j : s.Entry l V) (i : Slot) (u : Point) : |V i u| ≤ s.budget l := by
  by_cases h : u ∈ s.slab.strip
  · exact j.global.sup i u h
  rw [j.off u h,abs_zero]
  exact s.budget_nn _

theorem actual_sq (s : Setup) (l : ℝ) (E : Triple) (u : Point) :
    s.actual l E u ^ 2 = magnitude (s.period l E u) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

end Setup

end Ricci5.Kummer.Main
