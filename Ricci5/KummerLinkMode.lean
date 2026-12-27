import Ricci5.EguchiHansonLinkForms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! One real sector A cos λ dθ + sin λ (P dφ + C dψ), λ=mφ+nψ+δ. The coefficients of d are X cos λ, Y sin λ, (Z-cos θ Y) sin λ. At frequency zero use P,C without the sine factor. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


def X (m n p c : ℝ) := m*c-n*p
def Y (n a v : ℝ) := -n*a-v
def Z (m n t a u v : ℝ) := u+m*a+t*Y n a v
def H (m n a p c u v : ℝ) := a*X m n p c+p*Y n a v+c*(u+m*a)
def E (m n s t a p c u v : ℝ) :=
  (X m n p c ^ 2 + (s*Y n a v)^2 + Z m n t a u v ^ 2) / s

theorem fibre (m n s t a p c u v : ℝ) (hs : 0 < s) :
    |n * H m n a p c u v + (v*X m n p c+c*X m n u v)| ≤ E m n s t a p c u v := by
  have eq : n * H m n a p c u v + (v*X m n p c+c*X m n u v) =
      -2 * X m n p c * Y n a v := by unfold H X Y; ring
  rw [eq, abs_le]
  unfold E
  constructor
  · rw [neg_le, le_div_iff₀ hs]
    nlinarith only [sq_nonneg (X m n p c - s*Y n a v), sq_nonneg (Z m n t a u v)]
  · rw [le_div_iff₀ hs]
    nlinarith only [sq_nonneg (X m n p c + s*Y n a v), sq_nonneg (Z m n t a u v)]

theorem base_lower (m s t a p c u v : ℝ) (hs : 0 < s) :
    -(v*(p-t*c)+c*(u-(-s*c+t*v))) ≤ E m 0 s t a p c u v + H m 0 a p c u v := by
  rw [← sub_le_iff_le_add, E, le_div_iff₀ hs]
  unfold H Z X Y
  nlinarith only [sq_nonneg (m*c), sq_nonneg (s*v), sq_nonneg (u+m*a-t*v+s*c)]

theorem base_upper (m s t a p c u v : ℝ) (hs : 0 < s)
    (hst : s^2+t^2=1) (hm : 1 ≤ m^2) :
    v*p+c*u ≤ E m 0 s t a p c u v - H m 0 a p c u v := by
  rw [le_sub_iff_add_le, E, le_div_iff₀ hs]
  unfold H Z X Y
  nlinarith only [sq_nonneg (s*v-t*c), sq_nonneg (u+m*a-t*v-s*c),
    mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg c), congrArg (fun r => r*c^2) hst]

theorem invariant_upper (s t a p c u v : ℝ) (hs : 0 < s)
    (q d : ℝ) (hq : q = p-t*c) (hd : d = u-(-s*c+t*v)) :
    ((-s*q^2+t*(2*q*d))*s^2-t*q^2*(2*s*t))/(s^2)^2 - (v*q+c*d)
      ≤ E 0 0 s t a p c u v - H 0 0 a p c u v := by
  have hp : p=q+t*c := by linarith
  have hu : u=d-s*c+t*v := by linarith
  rw [hp, hu, le_sub_iff_add_le, E, le_div_iff₀ hs]
  unfold H Z X Y
  field_simp
  nlinarith only [sq_nonneg (s*(s*v+q)), sq_nonneg (s*(d-2*s*c)),
    sq_nonneg (s*d-2*t*q)]


end Ricci5.EguchiHanson.Link.Mode
