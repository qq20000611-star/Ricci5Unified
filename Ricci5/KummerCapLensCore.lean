import Ricci5.KummerCapLensLocation

/-! # Admissibility and compact bounds for all core parameters -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open Reading Panel AxialFamily
open Lens (zoom inspectAll)
open Outside (duration duration_pos)
open Metric
variable {L : Main.Setup} {i : Stage L} {c u v w : ℝ}

namespace Core
variable (A : Core i)

def spin := i.path A.t (Circle.exp A.u)
def mass := Mark.scale A.spin
def origin := center A.mass A.p A.u
def radius := shrink L * A.mass
def shift := start i.T A.radius A.t
def locate := zoom A.shift A.radius A.origin
def clockSize := L.ρ (L.b+A.t,A.u)
def gain (c : ℝ) := A.mass / A.clockSize^(c+1)

theorem band : Mark.Band A.spin := i.valid.ready.band _ _
theorem positive : 0 < A.mass := A.band.scale_pos
theorem small : 256*A.mass < patch := i.aperture _ _
theorem lower : Reading.floor i ≤ A.mass := band_floor i A.time (flat (0,A.u))
theorem upper : A.mass < 1 := tiny A.small.le
theorem active : A.t ∈ Ico 0 (duration L) := ⟨A.time.1,A.time.2.trans_lt i.bound⟩

theorem major : i.last ≤ A.clockSize := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  change _ ≤ base L A.t (flat (0,A.u)) ^ 2
  rw [i.squared,base_sq A.active]
  linarith [A.time.2,sq_nonneg (Kummer.Terminal.Mirror.q L.z ((flat (0,A.u)) 0))]

theorem clock_pos : 0 < A.clockSize := i.positive.trans_le A.major
theorem gain_pos (c : ℝ) : 0 < A.gain c :=
  div_pos A.positive (Real.rpow_pos_of_pos A.clock_pos _)

theorem compact_gain (k : 0 ≤ c+1) : A.gain c ∈ Icc 0 (1/i.last^(c+1)) :=
  ⟨(A.gain_pos c).le,div_le_div₀ zero_le_one A.upper.le (Real.rpow_pos_of_pos i.positive _)
    (Real.rpow_le_rpow i.positive.le A.major k)⟩

theorem admits : Admits i.T A.radius A.t := by
  refine ⟨mul_pos (shrink_pos L) A.positive,?_,A.time⟩
  unfold radius
  linarith [i.late,duration_bound L A.positive A.small.le,duration_pos L]

theorem bounded : A.shift ∈ Icc 0 i.T :=
  ⟨Admits.nn,by unfold shift; linarith [A.admits.end_le,sq_nonneg A.radius]⟩

theorem fits : A.shift + A.radius^2 ≤ i.T := A.admits.end_le

theorem inside (z : Y) : A.locate.Inside 1 i.T z :=
  Lens.zoom_inside A.bounded.1 (by simpa only [mul_one] using A.fits) _ _

theorem maps (m : z ∈ slab 1) : A.locate.act z ∈ slab i.T := A.admits.maps m

theorem clear (m : ‖z.2‖ ≤ 2) : lateral (frame A.mass (A.locate.act z).2) ∈ affineDomain :=
  valid L A.positive A.small.le A.bound m A.u

end Core

end Ricci5.CapLens
