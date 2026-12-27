import Ricci5.KummerHorizonSmoothEnergy
import Ricci5.KummerMarkBody
import Ricci5.KummerPencilStroke

/-! # Clearing the angular denominator in the Cartesian marking -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Bearing

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}
open Kummer.Forms
open scoped Quaternion
variable {a : ℝ} {B : ℍ}

def skew (v w : Spin) := (1/2:ℝ) • (Horizon.pure v * Horizon.pure w -
    Horizon.pure w * Horizon.pure v)

theorem world (B : ℍ) (v : Spin) :
    Horizon.pure (ALE.world B v) = B * ALE.body v * star B :=
  ALE.pure_flat (ALE.re_zero _ _ (show (ALE.body v).re = 0 from rfl))

theorem product (j : Quaternion.normSq B = 1) (v w : Spin) :
    Horizon.pure (ALE.world B v) * Horizon.pure (ALE.world B w) =
      B * (ALE.body v * ALE.body w) * star B := by
  rw [world,world,mul_assoc (B * ALE.body v),←mul_assoc (star B),←mul_assoc (star B),
    ALE.unit_left j,one_mul]
  simp only [mul_assoc]

theorem algebra (b t : ℝ) (v : Spin) :
    (1/2:ℝ) • (ALE.body (ALE.axis b) * ALE.body (ALE.velocity b t v) -
    ALE.body (ALE.velocity b t v) * ALE.body (ALE.axis b)) =
      b^2 • ALE.body (ALE.planarPart v) := by
  ext <;> simp [ALE.body_eq,ALE.axis,ALE.velocity,ALE.planarPart,imaginary] <;> ring

theorem motion (h : Band v) (w : Spin) :
    ∃ d, ALE.world (PeriodFrame.lift v) (ALE.velocity (magnitude v) d (spin v w)) = w := by
  have l := ray_diff v w
  have m := ALE.phase_first (A:=ray v w) (t:=0) (by rw [ray_zero]; exact h.1)
    l.differentiableAt
  rw [l.deriv] at m
  refine ⟨deriv (ALE.area (ray v w)) 0,?_⟩
  simp only [ALE.attitude,ALE.tangent,ALE.direction,ALE.area,ALE.spin,Function.comp_apply,
    ray_zero,h.angle] at m
  exact m

theorem skew_eq (h : Band v) (w : Spin) :
    skew v w = Horizon.square v •
      (PeriodFrame.lift v * ALE.body (ALE.planarPart (spin v w)) * star (PeriodFrame.lift v)) := by
  obtain ⟨d,l⟩ := motion h w
  unfold skew
  conv => lhs; rw [←ALE.oriented h.1,←l]
  rw [product h.unit,product h.unit,←sub_mul,←mul_sub,←smul_mul_assoc,
    ←Algebra.mul_smul_comm,algebra,Algebra.mul_smul_comm,smul_mul_assoc,Horizon.square_eq]

end Ricci5.Bearing
