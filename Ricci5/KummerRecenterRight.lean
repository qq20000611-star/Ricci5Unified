import Ricci5.KummerRecenterTest

/-! # Physical compact injections give a genuine right inverse at every sufficiently small area -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.Recenter

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open VolumeRead CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open Kummer.Residual
open ALE (Spin radius)
open Kummer.PeriodFrame (magnitude lift)
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I}
  {α : Spin} {bt bz bzz : ℝ} {W₀ Wt Wz Wzz F : Space4 → Mat4}

structure Small (α : Spin) : Prop where
  regular : ALE.regular α
  small : radius α ≤ 1/144

namespace Small
variable (h : Small α)
include h

theorem pos : 0 < radius α := Real.sqrt_pos.mpr h.regular.positive

theorem fits : 12 * radius α ≤ opening (magnitude α) := by
  change 12 * radius α ≤ Real.sqrt (radius α)
  apply (Real.le_sqrt (by linarith [h.pos]) h.pos.le).mpr
  nlinarith [mul_le_mul_of_nonneg_left h.small h.pos.le]

theorem injection (w₀ : Spin) : pick α (ALE.inject α w₀) = w₀ := by
  rw [pick_read h.regular,ExactCut.injected h.regular h.fits]

theorem int (w₀ : Spin) : Admissible (magnitude α) (ALE.inject α w₀) := by
  rw [← radius_sq h.regular,admissible h.pos]
  have p := h.fits
  rw [← radius_sq h.regular] at p
  have e : localizeMat (radius α^2) (ExactCut.mask (opening (radius α^2))) (ALE.inject α w₀) =
      ALE.inject α w₀ := by
    funext x
    rw [localizeMat]
    by_cases q : 6 * radius α ≤ ALE.rad (radius α ^ 2) (x 0)
    · rw [ALE.inject_support h.regular q,smul_zero]
    rw [ExactCut.full (opening_pos (sq_pos_of_pos h.pos)) (by linarith),one_smul]
  rw [e]
  exact ALE.inject_integrable h.regular w₀

end Small

def remove (α : Spin) (F : Space4 → Mat4) := F - ALE.inject α (pick α F)

theorem removed (h : Small α) (k : Admissible (magnitude α) F) :
    pick α (remove α F) = 0 := by
  rw [remove,pick_minus α k (h.int _),h.injection,sub_self]

end Ricci5.Recenter
