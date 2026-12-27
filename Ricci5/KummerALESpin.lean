import Ricci5.KummerALEModes

/-! # First and second material rates in the adapted orthonormal coframe -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

/-- b is the period length, d its rate, u the angular velocity of the
marking in the moving frame, and m = b / r⁴. -/
def drift (b m d : ℝ) (u : Spin) : Mat4 :=
  !![-m*d/2, 0, 0, 0;
     -(b*m)*u 0, m*d/2, -u 2, u 1;
     -(b*m)*u 1, u 2, m*d/2, -u 0;
     0, -(1-b*m)*u 1, (1-b*m)*u 0, -m*d/2]

def velocity (b d : ℝ) (u : Spin) : Spin := ![-b*u 1, b*u 0, d]
def material (A W : Mat4) := Aᵀ*W + W*A
def shear (b m d : ℝ) (u : Spin) := (drift b m d u)ᵀ + drift b m d u

theorem first (b m d : ℝ) (u : Spin) :
    shear b m d u = m • tensor (velocity b d u) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [shear,drift,tensor,velocity] <;> ring

/-- The symmetric part of the drift cancels the quadratic strain. -/
theorem corrected (A : Mat4) :
    material A (Aᵀ+A) - (Aᵀ+A)*(Aᵀ+A) = (Aᵀ+A)*A - A*(Aᵀ+A) := by
  unfold material
  noncomm_ring

theorem rotate (b m d : ℝ) (u v : Spin) :
    coefficient (tensor v * drift b m d u - drift b m d u * tensor v) =
    -crossProduct3 u v := by
  funext i
  fin_cases i <;> simp [coefficient,tensor,drift,crossProduct3] <;> ring

theorem connection_term (b m d : ℝ) (u : Spin) :
    coefficient (material (drift b m d u) (shear b m d u) - shear b m d u * shear b m d u) =
      m • -crossProduct3 u (velocity b d u) := by
  rw [show material (drift b m d u) (shear b m d u) - shear b m d u * shear b m d u =
      shear b m d u * drift b m d u - drift b m d u * shear b m d u from corrected _,
    first,Matrix.smul_mul,Matrix.mul_smul,←smul_sub,coefficient_smul,rotate]

end Ricci5.ALE
