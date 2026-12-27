import Ricci5.KummerImpulseModes

/-! # Exact expression of a pulse at an exterior observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Impulse

open Kummer Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix
open Weighted Metric Cylinder Upgrade
open Outside (duration duration_pos ρ component)
open Outer (physical angles)
open Reading Panel CapLens Optics
open Kummer.Main (Setup)
open BaseMetric (lateral height)
open Lens (zoom)
variable [FlatShape] {L : Setup} {c : ℝ} {a : Stage L} {n : ℕ} {j : J}
    {e : 0 ≤ c+1} {p : Ultrafilter ℕ} {z y : Y} {b : Bool} {x : E} {T t s r α : ℝ}
    {U : Tensor}

theorem prober (q : Probe a) (U : Tensor) (j : J) (z : Y) (c : ℝ) :
    forcing c (.inl q) U j z = amount q c * component U j
      (q.shift + q.radius^2*z.1,posn q z) := (mul_assoc _ _ _).symm

theorem position (q : Probe a) (m : ‖z.2‖ ≤ 2) (v : Outside.Modes n) (j : J) :
    component (a.pulse n v) j (q.shift + q.radius^2*z.1,posn q z) =
    gate q z * Outside.base L.z (duration L) v j (localize q z) := by
  have h : 0 < ρ (posn q z) := q.positive.trans_le (q.place m)
  rw [periodic]
  refine (Outside.component_eq (z:=(q.shift + q.radius^2*z.1,posn q z)) h _ _).trans ?_
  exact Outside.view (size q) L.z (duration L) v h j _

theorem formula (q : Probe a) (m : ‖z.2‖ ≤ 2) (v : Outside.Modes n) (c : ℝ) (j : J) :
    forcing c (.inl q) (a.pulse n v) j z = amount q c * gate q z *
      Outside.base L.z (duration L) v j (localize q z) := by
  rw [prober,position q m,mul_assoc]

theorem inactive (q : Probe a) (m : z ∈ slab 1) (h : ¬early q)
    (v : Outside.Modes n) (j : J) :
    Outside.base L.z (duration L) v j (localize q z) = 0 := by
  have d := duration_pos L
  have b : A6.Time.Ramp 0 (duration L) (duration L/4) (duration L/2) :=
    ⟨by linarith,by linarith,by linarith⟩
  change deriv _ (q.shift + q.radius^2*z.1) * _ = 0
  rw [b.support (off q h m),zero_mul]

end Ricci5.Impulse
