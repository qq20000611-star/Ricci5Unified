import Ricci5.KummerRecenterRight

/-! # The heat commutator uses at most one axial derivative of the unknown -/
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

def response (b bt bz bzz : ℝ) (W₀ Wz : Space4 → Mat4) (i : Fin 3) :=
  let L := Profile.first (ALE.testAxis i)
  (bt/b - bzz/b + (bz/b)^2)*pull L.step b W₀ -
    2*(bz/b)*pull L.step b Wz - (bz/b)^2*pull L.step.step b W₀

def annular (b : ℝ) (W₀ : Space4 → Mat4) (i : Fin 3) :=
  ALE.moment (Real.sqrt b) (ALE.testAxis i)
    (localizeMat b (ExactCut.flux (Real.sqrt b) (opening b)) W₀)

def drift (α : Spin) (bt bz bzz : ℝ) (W₀ Wz : Space4 → Mat4) :=
  rotate α (response (magnitude α) bt bz bzz W₀ Wz + annular (magnitude α) W₀)

def heat (ξ : Frame Space4 I) (b : ℝ) (W₀ Wt Wzz : Space4 → Mat4) :=
  Wt - Wzz - linear ξ b W₀

theorem leakage (ha : 0 < b) (q : Deck (Real.sqrt b) W₀) (ξ : Frame Space4 I) :
    measure b (linear ξ b W₀) = annular b W₀ := by
  let a := Real.sqrt b
  have h : 0 < a := Real.sqrt_pos.mpr ha
  have k : a^2 = b := Real.sq_sqrt ha.le
  funext i
  rw [measure,annular]
  change pull _ b _ = ALE.moment a _ (localizeMat b (ExactCut.flux a _) _)
  rw [← k,← ordinary h,mass_linear h q,mass_frame h,(ExactCut.commutation h q.1.some
    (opening_pos (sq_pos_of_pos h)) _).2]

theorem measure_heat (ha : 0 < b) (q : Deck (Real.sqrt b) W₀)
    (t : Admissible b Wt) (z : Admissible b Wzz) (ξ : Frame Space4 I) :
    measure b (heat ξ b W₀ Wt Wzz) =
      measure b Wt - measure b Wzz - annular b W₀ := by
  have k := linear_int (Real.sqrt_pos.mpr ha) q ξ
  rw [Real.sq_sqrt ha.le] at k
  rw [← leakage ha q ξ]
  funext i
  rw [measure,heat,(t.sub z).minus k,t.minus z]
  rfl

end Ricci5.Recenter
