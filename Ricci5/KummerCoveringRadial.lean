import Ricci5.KummerCoveringWeight
import Ricci5.KummerCapReadCut
import Ricci5.KummerAxialFamilyAperture

/-! # A smooth radial correction on the actual period family -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.CapMetric
open Kummer.PeriodFrame
open ALE (Spin)
open AxialFamily (patch fits)
variable {v w : Spin} {x y : C2} {r s : ℝ}

def magnitudeSq (v : Spin) := v 0^2 + v 1^2 + v 2^2

def radial (p : Spin × C2) : ℝ := Barrier.root (magnitudeSq p.1 + fibreSquare p.2)

theorem magnitudeSq_eq (v : Spin) : magnitudeSq v = Mark.scale v^4 := by
  unfold Mark.scale
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (show 0 ≤ PeriodFrame.magnitude v from Real.sqrt_nonneg _),
    PeriodFrame.magnitude_sq,PeriodFrame.horizontal_sq]
  rfl

theorem radial_eq (v : Spin) (x : C2) : radial (v,x) = Barrier.radius (Mark.scale v) x := by
  unfold radial Barrier.radius
  rw [magnitudeSq_eq]

theorem magnitudeSq_smooth : ContDiff ℝ ∞ magnitudeSq := by
  unfold magnitudeSq
  fun_prop

theorem fibre_smooth [FlatShape] : ContDiff ℝ ∞ fibreSquare :=
  (normSq_smooth.comp contDiff_snd).mul ((CapMetric.weight_smooth.comp contDiff_fst).pow 2)

theorem root_smooth (h : 0 < r) : ContDiffAt ℝ ∞ Barrier.root r :=
  (contDiffAt_id.sqrt h.ne').sqrt (Real.sqrt_pos.mpr h).ne'

theorem radial_smooth [FlatShape] (h : 0 < magnitudeSq v + fibreSquare x) :
    ContDiffAt ℝ ∞ radial (v,x) := by
  have g : ContDiff ℝ ∞ (fun p : Spin × C2 => magnitudeSq p.1 + fibreSquare p.2) :=
    (magnitudeSq_smooth.comp contDiff_fst).add (fibre_smooth.comp contDiff_snd)
  exact (root_smooth h).comp _ (f:=fun p : Spin × C2 => magnitudeSq p.1 + fibreSquare p.2) g.contDiffAt

variable [FlatShape]
def localValue (i : ChartIndex) (p : Spin × C2) : ℝ :=
  match i with
  | .cap _ _ => CapRead.keep patch p.2 * radial p
  | .window _ => 0

theorem nonneg (i : ChartIndex) (p : Spin × C2) : 0 ≤ localValue i p := by
  cases i
  · exact le_rfl
  exact mul_nonneg (Radial.cutoff_nonneg _) (Real.sqrt_nonneg _)

theorem local_smooth (i : ChartIndex) (h : Mark.Band v) (x : C2) :
    ContDiffAt ℝ ∞ (localValue i) (v,x) := by
  cases i
  · exact contDiffAt_const
  have d : 0 < magnitudeSq v + fibreSquare x := by
    rw [magnitudeSq_eq]
    exact Barrier.arg_pos h.scale_pos _
  exact ((CapRead.keep_smooth patch).comp contDiff_snd).contDiffAt.mul (radial_smooth d)

end Ricci5.Covering
