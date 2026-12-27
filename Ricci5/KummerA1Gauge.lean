import Ricci5.KummerA1SmoothInverse

/-! # The vector-valued time gauge of a moving coordinate map -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}
variable {W B : VF Ix} {b c : Ix}


def gauge (φ : Position) : VF Ix :=
  fun i z => ∑ j, mi (jac φ) i j z * Dt (part φ j) z

def Velocity (D : Set Y) (φ : Position) (W : VF Ix) :=
  ∀ z ∈ D, ∀ i, ∑ j, jac φ i j z * W j z = Dt (part φ i) z

def normalDrift (Z : Scalar) (A : MF N) : MF N :=
  fun i j z => Dt (A i j) z - X 0 (A i j) z * w₀ Z z

def W₁ (Z : Scalar) (A : MF N) := mm (mi A) (normalDrift Z A)

structure GaugeJet (D : Set Y) (Z : Scalar) (A : MF N) (W : VF Ix) : Prop where
  tangent : ∀ z ∈ D, W 0 (axis z) = w₀ Z z
  normal : ∀ z ∈ D, ∀ i : N, W i.succ (axis z) = 0
  slope : ∀ z ∈ D, ∀ i j : N, X j.succ (W i.succ) (axis z) = W₁ Z A i j z

theorem gauge_velocity (h : ∀ z ∈ D, mat (jac φ) z * (mat (jac φ) z)⁻¹ = 1) :
    Velocity D φ (gauge φ) := by
  intro z l i
  let v := fun i => Dt (part φ i) z
  have e := Matrix.mulVec_mulVec v (mat (jac φ) z) (mat (jac φ) z)⁻¹
  rw [h _ l,Matrix.one_mulVec] at e
  exact congrFun e i

theorem RegularChart.velocity (h : RegularChart S T R L a G Z A φ) :
    Velocity (cyl S T L) φ (gauge φ) := gauge_velocity (fun _ e => h.jright e)
theorem RegularChart.reg_gauge (h : RegularChart S T R L a G Z A φ) (p : Fraction a)
    (i : Ix) : Reg (cyl S T L) a 1 (gauge φ i) :=
  reg_sum fun j => ((h.inverse p i j).lower (by decide : 1 ≤ 2)).mul (h.jet.regular j).dt

theorem Velocity.unique (h : Velocity D φ W)
    (l : ∀ z ∈ D, (mat (jac φ) z)⁻¹ * mat (jac φ) z = 1) (i : Ix) :
    EqOn (gauge φ i) (W i) D := by
  intro z e
  have g : mat (jac φ) z *ᵥ vector W z = fun j => Dt (part φ j) z := funext (h z e)
  have r := Matrix.mulVec_mulVec (vector W z) (mat (jac φ) z)⁻¹ (mat (jac φ) z)
  rw [g,l z e,Matrix.one_mulVec] at r
  exact congrFun r i

end Ricci5.Kummer.AxisChart
