import Ricci5.KummerAxialFamilyCircle
import Ricci5.KummerMainApertures

/-! # A single gluing scale for every time strip and every trial phase -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialFamily

open Kummer Kummer.Terminal
open Kummer.AxisHeat (Ix E Y e slab Near Field)
open AtlasHeat
variable {p : Params} {T t M K r : ℝ} {z y : Y} {x : E} {U : Jet} {f : Fn}

open Kummer.Main Main.Setup PeriodFrame
variable {s : Setup} {l : ℝ} {H : Triple}

theorem small_family (s : Setup) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ l in 𝓝[>] 0, ∀ T, Cut s.slab T → ∀ H ∈ s.ball l, ∀ t y,
      Mark.scale (family s T l H t y) < δ := by
  filter_upwards [self_mem_nhdsWithin,
    (s.price_zero (d:=1) zero_lt_one 0).eventually (gt_mem_nhds (half_pos p))]
    with l a h T d H k t y
  change 0 < l at a
  let u : Point := (stamp s.slab T t,(y:ℂ).arg)
  have m : u ∈ s.domain := stamp_mem d t
  have q := unweighted m a (d:=1) zero_le_one
  rw [Real.rpow_one] at q
  exact (comparable m a k).2.trans_lt (by linarith)

variable [FlatShape]

def patch : ℝ := (coreRadius/2)^2/4

theorem fits : Collar.Fits patch := by
  have : 0 < (coreRadius/2)^2 := by have := coreRadius_pos; positivity
  constructor <;> unfold patch <;> linarith

theorem opening_fits (s : Setup) :
    ∀ᶠ l in 𝓝[>] 0, ∀ T, Cut s.slab T → ∀ H ∈ s.ball l, ∀ t y,
      256 * Mark.scale (family s T l H t y) < patch := by
  filter_upwards [small_family s (div_pos fits.pos (by norm_num : (0:ℝ)<256))]
    with l h T d H k t y
  linarith [h T d H k t y]

end Ricci5.AxialFamily
