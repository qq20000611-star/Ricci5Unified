import Ricci5.KummerMarkRescale
import Ricci5.KummerMarkSmoothSplice

/-! # Turning the frame beyond the entire moment support -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

def guide (v : Spin) := (64 / scale v) • v

variable (h : Band v)
include h

theorem guide_band : Band (guide v) := h.rescale (div_pos (by norm_num) h.scale_pos)

theorem guide_area : magnitude (guide v) = 64 * scale v := by
  rw [guide,magnitude_scale _ (div_pos (by norm_num) h.scale_pos),←h.sq]
  have := h.scale_pos
  field_simp

theorem guide_lift : lift (guide v) = lift v :=
  lift_scale _ (div_pos (by norm_num) h.scale_pos)

theorem guide_smooth : ContDiffAt ℝ ∞ guide v :=
  (contDiffAt_const.div h.smooth h.scale_pos.ne').smul contDiffAt_id

theorem guide_scale (k : 0 < r) : guide (r^4 • v) = r^2 • guide v := by
  have j : r^4 = (r^2)^2 := by ring
  rw [guide,j,scale_rescale _ (sq_pos_of_pos k),smul_smul,guide,smul_smul]
  congr 1
  have := h.scale_pos
  field_simp

theorem guide_spin (w : Spin) :
    spin (guide v) (fderiv ℝ guide v w) = spin v w := by
  have j : lift ∘ guide =ᶠ[𝓝 v] lift :=
    h.nearby.mono fun _ h => guide_lift h
  have k := (lift_smoothAt (guide_band h).1).differentiableAt (by simp)
  have e := j.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ k ((guide_smooth h).differentiableAt (by simp))] at e
  have a : fderiv ℝ lift (guide v) (fderiv ℝ guide v w) = fderiv ℝ lift v w :=
    DFunLike.congr_fun e w
  rw [spin,spin,guide_lift h,a]

end Ricci5.Collar
