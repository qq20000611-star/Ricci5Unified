import Ricci5.KummerRecenterPreservation
import Ricci5.KummerMainRawProjection

/-! # Testability of localized data and exact cancellation of the reference forcing -/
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

theorem inside (h : ALE.regular α) (e : ALE.Testable (radius α) Q) :
    Admissible (magnitude α) Q := by
  have a : 0 < radius α := Real.sqrt_pos.mpr h.positive
  rw [← radius_sq h,admissible a]
  intro w₀
  let b := radius α ^ 2
  let c (y : EulerShell) := ExactCut.mask (opening b) (ALE.rad b (fromEuler (radius α) (coords y) 0))
  have d : Continuous c := by
    unfold c
    apply (ExactCut.mask_smooth _).continuous.comp
    change Continuous (fun y : EulerShell => ALE.rad b (discRoot (radius α) y.1))
    unfold ALE.rad discRoot
    fun_prop
  have g : ∀ᵐ y ∂metricEndVolume (radius α) (radius α), ‖c y‖ ≤ 2 := by
    filter_upwards with y
    unfold c ExactCut.mask ExactCut.shape ExactCut.blend
    rw [Real.norm_eq_abs]
    generalize (2:ℝ) * ALE.rad b (fromEuler (radius α) (coords y) 0) / opening b = z
    apply abs_le.mpr
    constructor <;> linarith [cutoff_le_one z,cutoff_le_one (z/2),cutoff_le_one (z/4),
      cutoff_nonneg z,cutoff_nonneg (z/2),cutoff_nonneg (z/4)]
  refine (Integrable.bdd_mul (e w₀) d.aestronglyMeasurable g).congr ?_
  filter_upwards with y
  simp only [ALE.test,localizeMat,ALE.pair,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,c,b]

theorem preserved {A T : ℝ → Spin} {z : ℝ} (h : ∀ y, ALE.regular (A y))
    (d : ContDiff ℝ 2 A) (k : DifferentiableAt ℝ T t) (e : T t = A z)
    (s : Small (A z)) (c : ℝ) :
    pick (A z) (ALE.coreForce A T z t c) = ALE.project (A z) (ALE.coreForce A T z t c) := by
  rw [pick_read s.regular,ExactCut.thermal h d k e c
    (by linarith [s.fits,s.pos] : radius (A z) ≤ opening (magnitude (A z))/2),
    ALE.thermal h d k e c]

end Ricci5.Recenter
