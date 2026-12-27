import Ricci5.KummerMarkBand

/-! # Period-dependent forward and backward maps on the punctured double cover -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

def go (v : Spin) := Forms.twist (scale v) (lift v)
def back (v : Spin) := Forms.twist (scale v) (star (lift v))

theorem undo (q : ℍ) (u : Quaternion.normSq q = 1) (l : -(1/2:ℝ) ≤ q.re) (a : ℝ) (x : C2) :
    Forms.twist a (star q) (Forms.twist a q x) = x := by
  rw [Forms.twist,Forms.twist,quat.apply_symm_apply,undo_turn _ u l,quat.symm_apply_apply]

theorem twist_scale (q : ℍ) (a : ℝ) (hr : 0 < r) (x : C2) :
    Forms.twist (r*a) q (r • x) = r • Forms.twist a q x := by
  rw [Forms.twist,map_smul,turn_scale _ _ _ hr,map_smul,Forms.twist]

theorem go_scale (v : Spin) (hr : 0 < r) (x : C2) :
    go (r^2 • v) (r • x) = r • go v x := by
  rw [go,scale_rescale _ hr,lift_scale v (sq_pos_of_pos hr),twist_scale _ _ hr,go]

theorem back_scale (v : Spin) (hr : 0 < r) (x : C2) :
    back (r^2 • v) (r • x) = r • back v x := by
  rw [back,scale_rescale _ hr,lift_scale v (sq_pos_of_pos hr),twist_scale _ _ hr,back]

namespace Band
variable (h : Band v)
include h

theorem inverse (x : C2) : back v (go v x) = x := undo _ h.unit h.lower _ _

theorem star_unit : Quaternion.normSq (star (lift v)) = 1 := by simp [h.unit]

theorem star_lower : -(1/2:ℝ) ≤ (star (lift v)).re := by simpa using h.lower

theorem other (x : C2) : go v (back v x) = x := by
  simpa only [star_star] using! undo _ h.star_unit h.star_lower (scale v) x

variable [FlatShape]

theorem go_mass (x : C2) : flatNorm (go v x) = flatNorm x := twist_norm _ h.unit h.lower x
theorem back_mass (x : C2) : flatNorm (back v x) = flatNorm x := twist_norm _ h.star_unit h.star_lower x

theorem inner (e : flatNorm x < magnitude v) : go v =ᶠ[𝓝 x] id ∧ back v =ᶠ[𝓝 x] id := by
  rw [←h.sq] at e
  exact ⟨twist_inner_germ h.scale_pos _ e,twist_inner_germ h.scale_pos _ e⟩

theorem outer (e : 2*magnitude v < flatNorm x) :
    go v =ᶠ[𝓝 x] rotate (lift v) ∧ back v =ᶠ[𝓝 x] rotate (star (lift v)) := by
  rw [←h.sq] at e
  exact ⟨twist_outer_germ h.scale_pos h.unit e,twist_outer_germ h.scale_pos h.star_unit e⟩

end Band

end Ricci5.Mark
