import Ricci5.KummerRecenterProjection

/-! # The augmented source and the condition for recovering the unprojected equation -/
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

variable {K : Family} {p : Plane}
namespace Family
variable (k : K.Regular p)

structure Solves (K : Family) (ξ : Frame Space4 I) (F : Slice) (p : Plane) : Prop where
  regular : K.Regular p
  source : Admissible (K.area p) F
  equation : K.corrected ξ p = remove (K.phase p) F

variable (e : K.Solves ξ F p)
include e

theorem Solves.caloric : K.rate p = K.twice p := by
  have h := e.regular.small
  have m := (e.regular.project ξ).symm.trans
    ((congrArg (pick (K.phase p)) e.equation).trans (removed h e.source))
  exact sub_eq_zero.mp (zero_of_rotate h.regular m)

theorem Solves.actual (b : K.side p + pick (K.phase p) F = 0) : K.interior ξ p = F := by
  have h := e.equation
  rw [corrected,remove,eq_neg_of_add_eq_zero_right b] at h
  exact sub_left_inj.mp h

end Family

end Ricci5.Recenter
