import Ricci5.HopfCap
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Two affine coordinates on the Hopf sphere. Squaring the normal complex
coordinate removes the sign in the Kummer quotient. -/
noncomputable section
open Set Function
namespace Ricci5.Kummer.Hopf

def pair (z w : ℂ) : Source := ![z.re,z.im,w.re,w.im]
def first (x : Source) : ℂ := ⟨x 0,x 1⟩
def second (x : Source) : ℂ := ⟨x 2,x 3⟩
theorem pair_first_second (x : Source) : pair (first x) (second x)=x := by
  ext i
  fin_cases i <;> rfl

@[fun_prop] theorem continuous_first : Continuous first := by
  change Continuous (fun x : Source => Complex.mk (x 0) (x 1))
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop
@[fun_prop] theorem continuous_second : Continuous second := by
  change Continuous (fun x : Source => Complex.mk (x 2) (x 3))
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop
@[fun_prop] theorem continuous_pair : Continuous (fun p : ℂ × ℂ => pair p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [pair] <;> fun_prop

theorem mass_pair (z w : ℂ) : mass (pair z w) = Complex.normSq z + Complex.normSq w := by
  change z.re^2+z.im^2+w.re^2+w.im^2=_
  rw [Complex.normSq_apply,Complex.normSq_apply]
  ring

def fromSlope (s : ℂ) : Ray :=
  ![(1-Complex.normSq s)/(1+Complex.normSq s),2*s.re/(1+Complex.normSq s),2*s.im/(1+Complex.normSq s)]
def slope (v : Ray) : ℂ := ⟨v 1/(1+v 0),v 2/(1+v 0)⟩
private theorem posD (s : ℂ) : 0<1+Complex.normSq s := by linarith [Complex.normSq_nonneg s]
theorem north_factor (s : ℂ) : 1+fromSlope s 0 = 2/(1+Complex.normSq s) := by
  change 1+(1-Complex.normSq s)/(1+Complex.normSq s) = _
  field_simp [(posD s).ne']; ring
theorem north_pos (s : ℂ) : 0<1+fromSlope s 0 := by rw [north_factor]; exact div_pos (by norm_num) (posD _)

theorem size_fromSlope (s : ℂ) : size (fromSlope s) = 1 := by
  change ((1-Complex.normSq s)/(1+Complex.normSq s))^2+(2*s.re/(1+Complex.normSq s))^2+
    (2*s.im/(1+Complex.normSq s))^2=1
  field_simp [(posD s).ne']
  rw [Complex.normSq_apply]
  ring

theorem slope_fromSlope (s : ℂ) : slope (fromSlope s)=s := by
  apply Complex.ext
  · change (2*s.re/(1+Complex.normSq s))/(1+fromSlope s 0)=s.re
    rw [north_factor]; field_simp [(posD s).ne']
  · change (2*s.im/(1+Complex.normSq s))/(1+fromSlope s 0)=s.im
    rw [north_factor]; field_simp [(posD s).ne']

theorem fromSlope_slope {v : Ray} (hv : size v=1) (hn : 1+v 0≠0) : fromSlope (slope v)=v := by
  have hnrm : Complex.normSq (slope v)=(1-v 0)/(1+v 0) := by
    rw [Complex.normSq_apply]
    change (v 1/(1+v 0))*(v 1/(1+v 0))+(v 2/(1+v 0))*(v 2/(1+v 0))=_
    field_simp [hn]
    unfold size at hv
    nlinarith only [hv]
  have hden : 1+Complex.normSq (slope v)=2/(1+v 0) := by rw [hnrm]; field_simp [hn]; ring
  have h₀ : fromSlope (slope v) 0=v 0 := by
    change (1-Complex.normSq (slope v))/(1+Complex.normSq (slope v))=_
    rw [hden,hnrm]; field_simp [hn]; ring
  have h₁ : fromSlope (slope v) 1=v 1 := by
    change (2*(v 1/(1+v 0)))/(1+Complex.normSq (slope v))=_
    rw [hden]; field_simp [hn]
  have h₂ : fromSlope (slope v) 2=v 2 := by
    change (2*(v 2/(1+v 0)))/(1+Complex.normSq (slope v))=_
    rw [hden]; field_simp [hn]
  ext i
  fin_cases i
  exact h₀
  exact h₁
  exact h₂

@[fun_prop] theorem continuous_fromSlope : Continuous fromSlope := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [fromSlope] <;> fun_prop (disch := intro x; exact (posD x).ne')

theorem vector_on_line (z s : ℂ) : vector (pair z (s*z)) = mass (pair z (s*z)) • fromSlope s := by
  rw [mass_pair,Complex.normSq_mul]
  have hn := (posD s).ne'
  ext i
  fin_cases i
  · change z.re^2+z.im^2-(s*z).re^2-(s*z).im^2 =
      _*((1-Complex.normSq s)/(1+Complex.normSq s))
    field_simp [hn]; simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  · change 2*(z.re*(s*z).re+z.im*(s*z).im) = _*(2*s.re/(1+Complex.normSq s))
    field_simp [hn]; simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  · change 2*(z.re*(s*z).im-z.im*(s*z).re) = _*(2*s.im/(1+Complex.normSq s))
    field_simp [hn]; simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring

theorem line_of_vector {z w : ℂ} {v : Ray} (hn : 1+v 0≠0)
    (h : mass (pair z w) • v=vector (pair z w)) : w=slope v*z := by
  let A := mass (pair z w)
  by_cases ha : A=0
  · have e := (mass_eq_zero_iff _).mp ha
    have z₀ : z=0 := Complex.ext (congrFun e 0) (congrFun e 1)
    have w₀ : w=0 := Complex.ext (congrFun e 2) (congrFun e 3)
    simp [z₀,w₀]
  have h₀ : A*v 0=z.re^2+z.im^2-w.re^2-w.im^2 := congrFun h 0
  have h₁ : A*v 1=2*(z.re*w.re+z.im*w.im) := congrFun h 1
  have h₂ : A*v 2=2*(z.re*w.im-z.im*w.re) := congrFun h 2
  have hA : A=z.re^2+z.im^2+w.re^2+w.im^2 := rfl
  have r : A*((1+v 0)*w.re-(v 1*z.re-v 2*z.im))=0 := by
    linear_combination w.re*hA + w.re*h₀-z.re*h₁+z.im*h₂
  have t : A*((1+v 0)*w.im-(v 1*z.im+v 2*z.re))=0 := by
    linear_combination w.im*hA + w.im*h₀-z.im*h₁-z.re*h₂
  have hr := (mul_eq_zero.mp r).resolve_left ha
  have ht := (mul_eq_zero.mp t).resolve_left ha
  apply Complex.ext
  · change w.re=v 1/(1+v 0)*z.re-v 2/(1+v 0)*z.im
    field_simp [hn]; linarith only [hr]
  · change w.im=v 1/(1+v 0)*z.im+v 2/(1+v 0)*z.re
    field_simp [hn]; linarith only [ht]

def swapRay (v : Ray) : Ray := ![-v 0,v 1,-v 2]
theorem swapRay_swap (v : Ray) : swapRay (swapRay v)=v := by
  ext i; fin_cases i <;> simp [swapRay]
theorem size_swapRay (v : Ray) : size (swapRay v)=size v := by
  change (-v 0)^2+(v 1)^2+(-v 2)^2=_; simp [size]
theorem swapRay_smul (c : ℝ) (v : Ray) : swapRay (c • v)=c • swapRay v := by
  ext i; fin_cases i <;> simp [swapRay]
theorem vector_swap (z w : ℂ) : vector (pair w z)=swapRay (vector (pair z w)) := by
  ext i; fin_cases i <;> simp (config := {decide := true}) [vector,pair,swapRay] <;> ring

theorem overlap_slopes {v : Ray} (hv : size v=1) (hn : 1+v 0≠0) (hs : 1-v 0≠0) :
    slope (swapRay v)*slope v=1 := by
  apply Complex.ext
  · change v 1/(1+ -v 0)*(v 1/(1+v 0))-(-v 2/(1+ -v 0))*(v 2/(1+v 0))=1
    rw [←sub_eq_add_neg]
    field_simp [hn,hs]
    unfold size at hv
    nlinarith only [hv]
  · change v 1/(1+ -v 0)*(v 2/(1+v 0))+(-v 2/(1+ -v 0))*(v 1/(1+v 0))=0
    rw [←sub_eq_add_neg]
    field_simp [hn,hs]; ring

theorem affine_transition_smooth : ContDiffOn ℂ ⊤
    (fun p : ℂ × ℂ => (p.1⁻¹,p.1^2*p.2)) {p | p.1≠0} := by
  apply ContDiffOn.prodMk
  · exact contDiff_fst.contDiffOn.inv (fun _ h => h)
  · fun_prop
end Ricci5.Kummer.Hopf
