import Ricci5.KummerALECover

/-! # Exact flat rotation and the residual shift on the marked end -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate Quaternion
variable {p y j : C2} {c e : ℂ} {side : Bool}

open Kummer.Forms
variable {Q : ℝ → ℍ}

def orbit (u : Spin) (y : C2) := coverVector (slant u) (ALE.twist u) y
def planarPart (u : Spin) : Spin := ![u 0,u 1,0]
def loss (b w : ℝ) := 1 - turn b w
def tiltError (b : ℝ) (u : Spin) (y : C2) :=
  loss b (flatNorm y) • orbit (planarPart u) y

theorem orbit_quaternion (u : Spin) (y : C2) :
    quat (orbit u y) = (1/2:ℝ) • (body u * quat y) := by
  ext <;> simp [orbit,coverVector,slant,ALE.twist,body_eq,PeriodFrame.imaginary,quat,
    Complex.mul_re,Complex.mul_im] <;> ring

theorem shift_error (b : ℝ) (u : Spin) (y : C2) :
    orbit u y - coverShift b u y = tiltError b u y := by
  apply Prod.ext <;>
    simp [tiltError,loss,coverShift,orbit,planarPart,slant,ALE.twist,coverVector,
      Complex.real_smul] <;> ring

theorem real_vanish (h : DifferentiableAt ℝ Q t)
    (k : ∀ᶠ s in 𝓝 t, Quaternion.normSq (Q s) = 1) :
    (star (Q t) * deriv Q t).re = 0 := by
  have a : star (star (Q t) * deriv Q t) = -(star (Q t) * deriv Q t) := by
    rw [star_mul,star_star,lie_algebra h.hasDerivAt k]
  have b := congrArg (fun y : ℍ => y.re) a
  simp only [Quaternion.re_star,QuaternionAlgebra.re_neg] at b
  linarith

theorem orbit_rate (h : DifferentiableAt ℝ Q t)
    (k : ∀ᶠ s in 𝓝 t, Quaternion.normSq (Q s) = 1) (y : C2) :
    (Q t) * quat (orbit (angular Q t) y) = deriv Q t * quat y := by
  rw [orbit_quaternion,angular,map_smul,Algebra.smul_mul_assoc,smul_smul,
    show (1/2:ℝ)*2=1 by norm_num,one_smul,body_axes (real_vanish h k),←mul_assoc,
    ←mul_assoc,unit_right k.self_of_nhds,one_mul]

theorem marked_rate (h : DifferentiableAt ℝ Q t)
    (k : ∀ᶠ s in 𝓝 t, Quaternion.normSq (Q s) = 1) (b : ℝ) (y : C2) :
    deriv Q t * quat y - Q t * quat (coverShift b (angular Q t) y) =
      Q t * quat (tiltError b (angular Q t) y) := by
  rw [←orbit_rate h k,←mul_sub,←map_sub,shift_error]

end Ricci5.ALE
