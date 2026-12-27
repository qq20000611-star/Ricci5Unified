import Ricci5.KummerReadingDetection
import Ricci5.KummerLensHeat

/-! # Spatial separation and valid clocks on enlarged regular charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

namespace OuterPoint
variable (h : OuterPoint a t x)
include h

theorem admits : Admits a.T (span L x) t := Reading.admits a h.regular h.time
theorem marked : t ∈ Ico 0 (duration L) := ⟨h.time.1,h.time.2.trans_lt a.bound⟩
theorem positive (c : ℝ) : 0 < weight L c t x := weight_pos L c t h.regular

def locate (a : Stage L) (t : ℝ) (x : E) :=
  Lens.zoom (start a.T (span L x) t) (span L x) x

theorem inside (z : Y) : (locate a t x).Inside 1 a.T z :=
  Lens.zoom_inside Admits.nn (by simpa only [mul_one] using h.admits.end_le) _ _

theorem maps (m : z ∈ slab 1) : (locate a t x).act z ∈ slab a.T := h.admits.maps m

theorem dist (m : ‖z.2‖ ≤ 2) : ‖((locate a t x).act z).2-x‖ ≤ 2*span L x := by
  change ‖(x+span L x • z.2)-x‖ ≤ _
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos h.admits.pos,mul_comm]
  exact mul_le_mul_of_nonneg_right m h.admits.pos.le

theorem separate (m : ‖z.2‖ ≤ 2) :
    ρ x / 2 < ρ ((locate a t x).act z).2 ∧ ρ ((locate a t x).act z).2 < 2*ρ x := by
  have e : ρ x ≤ ρ ((locate a t x).act z).2 + ‖((locate a t x).act z).2-x‖ := by
    rw [norm_sub_rev]; exact physical.dist_lip _ _
  have f : ρ ((locate a t x).act z).2 ≤ ρ x + ‖((locate a t x).act z).2-x‖ :=
    physical.dist_lip _ _
  constructor <;> linarith [h.dist m,width L x,h.regular]

theorem clear (m : ‖z.2‖ ≤ 2) : 0 < ρ ((locate a t x).act z).2 :=
  (half_pos h.regular).trans (h.separate m).1

end OuterPoint

end Ricci5.Reading
