import Ricci5.KummerVolumeReadAlgebra

/-! # Normalized vector readings and the scalar test family -/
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

def rotate (α w₀ : Spin) := ALE.world (lift α) (fun i => w₀ i / Real.pi^2)

theorem rotate_sub (α p q : Spin) : rotate α (p - q) = rotate α p - rotate α q := by
  simp only [rotate,← ALE.world_sub]
  congr 1
  funext i
  simp only [Pi.sub_apply,sub_div]

theorem rotate_zero (α : Spin) : rotate α 0 = 0 := by
  simpa [rotate] using! ALE.world_zero (lift α)

theorem zero_of_rotate (p : ALE.regular α) (h : rotate α w₀ = 0) : w₀ = 0 := by
  have d := Kummer.PeriodFrame.lift_unit p
  have q := congrArg (ALE.localAxes (lift α)) (h.trans (rotate_zero α).symm)
  unfold rotate at q
  rw [ALE.local_world d,ALE.local_world d] at q
  funext i
  exact (div_left_inj' (by positivity : Real.pi^2 ≠ 0)).mp (congrFun q i)

def measure (b : ℝ) (Q : Space4 → Mat4) : Spin :=
  fun i => pull (Profile.first (ALE.testAxis i)) b Q

def pick (α : Spin) (Q : Space4 → Mat4) := rotate α (measure (magnitude α) Q)

theorem pick_minus (α : Spin) (h : Admissible (magnitude α) Q) (k : Admissible (magnitude α) T) :
    pick α (Q-T) = pick α Q - pick α T := by
  have r : measure (magnitude α) (Q-T) = measure (magnitude α) Q - measure (magnitude α) T :=
    funext fun _ => h.minus k _
  rw [pick,r,rotate_sub]
  rfl

theorem radius_sq (h : ALE.regular α) : radius α ^ 2 = magnitude α :=
  Real.sq_sqrt h.positive.le

theorem pick_read (h : ALE.regular α) (Q : Space4 → Mat4) :
    pick α Q = CapTest.read α (ExactCut.mask (opening (magnitude α))) Q := by
  have k : 0 < radius α := Real.sqrt_pos.mpr h.positive
  unfold pick measure rotate CapTest.read ALE.project
  rw [← radius_sq h]
  simp only [← ordinary k,Real.sqrt_sq k.le]

end Ricci5.Recenter
