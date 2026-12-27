import Ricci5.KummerReferenceTriple

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Two local smooth choices of frame. A nonzero period is allowed to point in any direction, including both poles of the original angular coordinates. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric PeriodFrame
set_option maxHeartbeats 2300000

namespace PoleFrame
local notation "∞" => (⊤ : ℕ∞)
def unitPart (p : Period) (i : Fin 3) := p i / magnitude p
def seed (s : Bool) (x y z : ℝ) : ℍ :=
  if s then ⟨-z,y,1-x,0⟩ else ⟨1+x,0,-z,y⟩
def rad (s : Bool) (x : ℝ) := if s then 2*(1-x) else 2*(1+x)
def facing (s : Bool) (x : ℝ) : Prop := if s then x < -(1/2) else -(7/8) < x
def domain (s : Bool) : Set Period := {p | 0 < magnitude p ∧ facing s (unitPart p 0)}
def spin (s : Bool) (p : Period) : ℍ :=
  (Real.sqrt (rad s (unitPart p 0)))⁻¹ • seed s (unitPart p 0) (unitPart p 1) (unitPart p 2)

theorem cover {p : Period} (hp : 0 < magnitude p) :
    ∃ s, 1/8 ≤ rad s (unitPart p 0) ∧ p ∈ domain s := by
  by_cases h : unitPart p 0 < -(3/4)
  · exact ⟨true,by simp only [rad,ite_true]; linarith, hp,by simp [facing]; linarith⟩
  · exact ⟨false,by simp [rad]; linarith, hp,by simp [facing]; linarith⟩

theorem mag (p : Period) : magnitude p = Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
  rw [magnitude,horizontal,Real.sq_sqrt (by positivity)]

theorem sphere {p : Period} (hp : 0 < magnitude p) :
    unitPart p 0 ^ 2 + unitPart p 1 ^ 2 + unitPart p 2 ^ 2 = 1 := by
  have h : magnitude p ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [mag,Real.sq_sqrt (by positivity)]
  unfold unitPart
  field_simp
  linarith

theorem rad_pos {s : Bool} {x : ℝ} (h : facing s x) : 0 < rad s x := by
  cases s <;> simp [facing,rad] at * <;> linarith

theorem spin_spec {p : Period} {s : Bool} (hp : p ∈ domain s) :
    Quaternion.normSq (spin s p) = 1 ∧ -(1/2:ℝ) < (spin s p).re ∧
    ∀ i, (star (spin s p)*component i*spin s p).imI = unitPart p i := by
  let x := unitPart p 0
  let y := unitPart p 1
  let z := unitPart p 2
  have sph : x^2 + y^2 + z^2 = 1 := sphere hp.1
  have face : facing s x := hp.2
  have pos : 0 < rad s x := rad_pos face
  have norm : Quaternion.normSq (seed s x y z) = rad s x := by
    rw [Quaternion.normSq_def']
    cases s <;> simp [seed,rad] <;> linarith
  have rot : seed s x y z * imaginary 1 0 0 = imaginary x y z * seed s x y z := by
    cases s <;> ext <;>
      simp [seed,imaginary] <;>
      nlinarith only [sph]
  have unit : Quaternion.normSq (spin s p) = 1 := by
    change Quaternion.normSq ((Real.sqrt (rad s x))⁻¹ • seed s x y z)=1
    rw [Quaternion.normSq_smul,norm,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  have carries : spin s p * imaginary 1 0 0 * star (spin s p) = imaginary x y z := by
    have eq : spin s p * imaginary 1 0 0 = imaginary x y z * spin s p := by
      change ((Real.sqrt (rad s x))⁻¹ • seed s x y z) * _ = _ * ((Real.sqrt (rad s x))⁻¹ • seed s x y z)
      rw [smul_mul_assoc,mul_smul_comm,rot]
    rw [eq,mul_assoc,Quaternion.self_mul_star,unit]
    simp
  refine ⟨unit,?_,?_⟩
  · change -(1/2:ℝ) < (Real.sqrt (rad s x))⁻¹ * (seed s x y z).re
    rw [inv_mul_eq_div,lt_div_iff₀ (Real.sqrt_pos.mpr pos)]
    have sq := Real.sq_sqrt pos.le
    have sp := Real.sqrt_pos.mpr pos
    cases s
    · change -(1/2:ℝ) * Real.sqrt (rad false x) < 1+x
      change -(7/8:ℝ) < x at face
      linarith
    · have est : 4*z^2 < rad true x := by
        simp [rad,facing] at face ⊢
        nlinarith [sq_nonneg y]
      simp only [seed,ite_true]
      nlinarith
  · intro i
    rw [conjugate_first,carries]
    fin_cases i <;> simp [component,imaginary,x,y,z]

end PoleFrame

end Ricci5.Kummer.Forms
