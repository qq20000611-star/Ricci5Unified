import Ricci5.KummerMotionVelocity
import Ricci5.KummerHeatGaugeRaw
import Ricci5.KummerHeatGaugeDeTurck

/-! # Straightening the smooth metric furnished by heat coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

open Kummer.AxisHeat HeatJet HeatChange
open AtlasHeat hiding Square
variable {D R : Set Y} {T α : ℝ} {m : Ix → Ix → Field} {φ ψ : Ix → Field}

def pack (z : Z) : Y := (z.1,eu z.2)
def unpack (y : Y) : Z := (y.1,eu.symm y.2)

@[simp] theorem pack_back (y : Y) : pack (unpack y) = y := by simp [pack,unpack]
@[simp] theorem unpack_back (z : Z) : unpack (pack z) = z := by simp [pack,unpack]

theorem pack_smooth : ContDiff ℝ ∞ pack := contDiff_fst.prodMk (eu.contDiff.comp contDiff_snd)
theorem unpack_smooth : ContDiff ℝ ∞ unpack :=
  contDiff_fst.prodMk (eu.symm.contDiff.comp contDiff_snd)

variable (r : Classical T α m D)
include r

theorem gauged (u : pack z ∈ D) : Gauged (field m) z :=
  ⟨(r.regular u).at_point,fun i j =>
    ((r.inv_smooth i j).contDiffAt (r.domain.openSet.mem_nhds u)).comp z pack_smooth.contDiffAt,
    fun i j => r.deturck u i j⟩

theorem smooth_inverse (u : pack z ∈ D) (i j : Ix) :
    ContDiffAt ℝ ∞ (inverseEntry (field m) i j) z := by
  have w := r.domain.openSet.mem_nhds u
  apply (((r.smooth i j).contDiffAt w).comp z pack_smooth.contDiffAt).congr_of_eventuallyEq
  filter_upwards [pack_smooth.continuous.continuousAt.eventually w] with y h
  exact congrArg (fun U : MetricMatrix => U i j) (r.inverse h)

theorem local_solution (u : pack z ∈ D) :
    ∃ F G, Pair F G ∧ move F z = z ∧
      ∀ᶠ y in 𝓝 z, Follows F (field m) y ∧ Solution (pull F (field m)) y := by
  have w : ∀ᶠ y in 𝓝 z, pack y ∈ D :=
    pack_smooth.continuous.continuousAt.eventually (r.domain.openSet.mem_nhds u)
  exact gauge_change (w.mono fun _ h => gauged r h)
    (w.mono fun _ h => smooth_inverse r h)

end Ricci5.Motion
