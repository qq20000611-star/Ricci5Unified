import Ricci5.KummerChannelSmooth
import Ricci5.KummerMotionLocal
import Ricci5.KummerMotionTransition

/-! # Expressing a heat transition in the fixed linear model -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.Channel

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

open Matrix
variable {a b c : Law} {θ : Ix → Field}

open LocalCoords
variable {m n : Ix → Ix → Field}

open Motion LocalMetric
variable {p : Motion.Z}

def coordinates (φ : Ix → Field) (p : Motion.Z) : Space5 := fun i => φ i (pack p)
def fields (P : Motion.Map) (i : Ix) (y : Y) := P (unpack y) i

@[simp] theorem field_coords (φ : Ix → Field) : fields (coordinates φ) = φ := by
  funext i y; simp [fields,coordinates]
@[simp] theorem coord_fields (P : Motion.Map) : coordinates (fields P) = P := by
  funext z i; simp [fields,coordinates]

theorem real_then (φ ψ : Ix → Field) :
    coordinates (thenMap φ ψ) = coordinates ψ ∘ Motion.move (coordinates φ) := rfl

theorem real_move (φ : Ix → Field) (p : Motion.Z) :
    moveTo φ (pack p) = pack (Motion.move (coordinates φ) p) := rfl

theorem real_diff (h : ∀ i, DifferentiableAt ℝ (φ i) (pack p)) :
    Motion.J (coordinates φ) p = diff φ (pack p) := by
  ext i j
  exact HeatGauge.eu_partial (F:=φ i) (x:=p.2) (t:=p.1) (h i) j

theorem real_smooth {k : WithTop ℕ∞} (h : ∀ i, ContDiffAt ℝ k (φ i) (pack p))
    (w : k ≤ ∞) : ContDiffAt ℝ k (coordinates φ) p :=
  contDiffAt_pi.mpr fun i => (h i).comp _ (pack_smooth.contDiffAt.of_le w)

theorem real_c1 (h : MapAt (moveTo φ) (pack p)) :
    ContDiffAt ℝ 1 (coordinates φ) p := by
  apply real_smooth _ (by simp)
  exact fun i => contDiffAt_euclidean.mp h.c.snd i

theorem covariant (v : Morph T α (plain m) (plain n) φ (pack p))
    (d : ∀ i, DifferentiableAt ℝ (φ i) (pack p)) :
    HeatGauge.field m p.1 p.2 = Motion.pull (coordinates φ) (HeatGauge.field n) p.1 p.2 := by
  change (base (plain m) (pack p))⁻¹ =
    (Motion.J (coordinates φ) p)ᵀ * (base (plain n) (moveTo φ (pack p)))⁻¹ *
      Motion.J (coordinates φ) p
  let K := diff φ (pack p)
  have w := (Matrix.isUnit_iff_isUnit_det K).mp v.frame
  rw [v.push,real_diff d,Matrix.mul_inv_rev,Matrix.mul_inv_rev,←Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (K.isUnit_det_transpose w),one_mul,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ w,mul_one]

end Ricci5.Channel
