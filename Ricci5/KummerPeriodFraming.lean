import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! A single-valued smooth quaternion frame for all three-component periods
off the polar axis. The equatorial loop is expressed in Cartesian coordinates,
so there is no angular branch cut in the marking of the cap. -/
noncomputable section
open scoped Quaternion
namespace Ricci5.Kummer.PeriodFrame

abbrev Period := Fin 3 → ℝ
def imaginary (x y z : ℝ) : ℍ := ⟨0,x,y,z⟩
def equatorial (u v : ℝ) : ℍ := ⟨(1+u)/2,v/2,(1-u)/2,v/2⟩
private def tilt (u v t n : ℝ) : ℍ := ⟨1+t,n*v,-(n*u),0⟩
private def divisor (t : ℝ) := Real.sqrt (2*(1+t))
private def normalized (u v t n : ℝ) : ℍ := (divisor t)⁻¹ • (tilt u v t n * equatorial u v)

theorem equatorial_unit {u v : ℝ} (hc : u^2+v^2=1) : Quaternion.normSq (equatorial u v)=1 := by
  rw [Quaternion.normSq_def']; dsimp [equatorial]; linarith only [hc]

theorem equatorial_rotation {u v : ℝ} (hc : u^2+v^2=1) :
    equatorial u v * imaginary 1 0 0 = imaginary u v 0 * equatorial u v := by
  ext <;> simp [equatorial,imaginary,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>
    nlinarith only [hc]

private theorem tilt_norm {u v t n : ℝ} (hc : u^2+v^2=1) (hs : t^2+n^2=1) :
    Quaternion.normSq (tilt u v t n)=2*(1+t) := by
  rw [Quaternion.normSq_def']; dsimp [tilt]
  linear_combination n^2*hc+hs

private theorem tilt_rotation {u v t n : ℝ} (hc : u^2+v^2=1) (hs : t^2+n^2=1) :
    tilt u v t n * imaginary u v 0 = imaginary (t*u) (t*v) n * tilt u v t n := by
  ext <;> simp [tilt,imaginary,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>
    nlinarith only [congrArg (fun y : ℝ => y*u) hs,congrArg (fun y : ℝ => y*v) hs,
      congrArg (fun y : ℝ => y*n) hc,congrArg (fun y : ℝ => y*(t*n)) hc]

private theorem normalized_unit {u v t n : ℝ} (hc : u^2+v^2=1) (hs : t^2+n^2=1) (ht : 0≤t) :
    Quaternion.normSq (normalized u v t n)=1 := by
  have hd : 0<2*(1+t) := by linarith
  rw [normalized,Quaternion.normSq_smul,map_mul,tilt_norm hc hs,equatorial_unit hc,mul_one,
    inv_pow,divisor,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']

private theorem normalized_rotation {u v t n : ℝ} (hc : u^2+v^2=1) (hs : t^2+n^2=1) :
    normalized u v t n * imaginary 1 0 0 = imaginary (t*u) (t*v) n * normalized u v t n := by
  rw [normalized,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_assoc,equatorial_rotation hc,
    ←mul_assoc,tilt_rotation hc hs,mul_assoc]

private theorem normalized_re {u v t n : ℝ} (hc : u^2+v^2=1) :
    (normalized u v t n).re=((1+t)*(1+u)/2 - n*(1-u)/2)/divisor t := by
  change (divisor t)⁻¹*(tilt u v t n * equatorial u v).re=_
  have h : (tilt u v t n * equatorial u v).re=(1+t)*(1+u)/2-n*(1-u)/2 := by
    simp only [tilt,equatorial,Quaternion.re_mul]
    linear_combination -n/2*hc
  rw [h]; ring

def horizontal (p : Period) := Real.sqrt (p 0^2+p 1^2)
def magnitude (p : Period) := Real.sqrt ((horizontal p)^2+p 2^2)

def lift (p : Period) := normalized (p 0/horizontal p) (p 1/horizontal p)
  (horizontal p/magnitude p) (p 2/magnitude p)

private theorem data {p : Period} (hh : 0<horizontal p) :
    0<magnitude p ∧ (p 0/horizontal p)^2+(p 1/horizontal p)^2=1 ∧
      (horizontal p/magnitude p)^2+(p 2/magnitude p)^2=1 := by
  have hsum : 0<(horizontal p)^2+p 2^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _)
  have hmag : 0<magnitude p := Real.sqrt_pos.mpr hsum
  have h₁ : (horizontal p)^2=p 0^2+p 1^2 := Real.sq_sqrt (by positivity)
  have h₂ : (magnitude p)^2=(horizontal p)^2+p 2^2 := Real.sq_sqrt hsum.le
  refine ⟨hmag,?_,?_⟩
  · field_simp [hh.ne']; linarith
  · field_simp [hmag.ne']; linarith

theorem lift_unit {p : Period} (hh : 0<horizontal p) : Quaternion.normSq (lift p)=1 := by
  obtain ⟨hm,hc,hs⟩ := data hh
  exact normalized_unit hc hs (div_nonneg hh.le hm.le)

/-- Conjugation rotates the reference period i to p/|p|. -/
theorem lift_carries {p : Period} (hh : 0<horizontal p) : lift p * imaginary 1 0 0 * star (lift p) =
    imaginary (p 0/magnitude p) (p 1/magnitude p) (p 2/magnitude p) := by
  obtain ⟨hm,hc,hs⟩ := data hh
  have hx (x : ℝ) : horizontal p/magnitude p*(x/horizontal p)=x/magnitude p := by
    field_simp [hh.ne',hm.ne']
  have he := normalized_rotation hc hs
  rw [hx,hx] at he
  change lift p * imaginary 1 0 0 =
    imaginary (p 0/magnitude p) (p 1/magnitude p) (p 2/magnitude p) * lift p at he
  rw [he,mul_assoc,Quaternion.self_mul_star,lift_unit hh]
  simp

/-- Uniform room for interpolating to the identity throughout the band
where the absolute third component is at most half the norm. -/
theorem lift_re_lower {p : Period} (hh : 0<horizontal p) (hband : |p 2/magnitude p|≤1/2) :
    -(1/2:ℝ) ≤ (lift p).re := by
  obtain ⟨hm,hc,_⟩ := data hh
  let u := p 0/horizontal p
  let v := p 1/horizontal p
  let t := horizontal p/magnitude p
  let n := p 2/magnitude p
  have ht : 0≤t := div_nonneg hh.le hm.le
  have hu : |u|≤1 := by
    have hu2 : u^2≤1 := by linarith only [hc,sq_nonneg v]
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have hu' := abs_le.mp hu
  have hd : 1 ≤ divisor t := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  change _ ≤ (normalized u v t n).re
  rw [normalized_re hc,le_div_iff₀ (zero_lt_one.trans_le hd)]
  have ha := mul_nonneg (by linarith : 0≤1+t) (by linarith : 0≤1+u)
  have hb := mul_le_mul_of_nonneg_right (abs_le.mp hband).2 (by linarith : 0≤1-u)
  change n*(1-u)≤_ at hb
  nlinarith

private theorem quat_smoothAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : E → ℝ} {x : E} {k : WithTop ℕ∞}
    (ha : ContDiffAt ℝ k a x) (hb : ContDiffAt ℝ k b x)
    (hc : ContDiffAt ℝ k c x) (hd : ContDiffAt ℝ k d x) :
    ContDiffAt (F:=ℍ) ℝ k (fun y => ⟨a y,b y,c y,d y⟩) x := by
  have he (u v w t : ℝ) : (⟨u,v,w,t⟩ : ℍ) =
      u • (1:ℍ) + v • imaginary 1 0 0 + w • imaginary 0 1 0 + t • imaginary 0 0 1 := by
    ext <;> simp [imaginary]
  simp_rw [he]
  exact (((ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)).add (hc.smul contDiffAt_const)).add
    (hd.smul contDiffAt_const)

theorem lift_smoothAt {p : Period} (hh : 0<horizontal p) :
    ContDiffAt ℝ (⊤ : ℕ∞) lift p := by
  have hxy : 0<p 0^2+p 1^2 := (Real.sqrt_pos.mp hh)
  have hm := (data hh).1
  have hH : ContDiffAt ℝ (⊤ : ℕ∞) horizontal p :=
    (((contDiff_apply ℝ ℝ 0).contDiffAt.pow 2).add ((contDiff_apply ℝ ℝ 1).contDiffAt.pow 2)).sqrt hxy.ne'
  have hM : ContDiffAt ℝ (⊤ : ℕ∞) magnitude p :=
    ((hH.pow 2).add ((contDiff_apply ℝ ℝ 2).contDiffAt.pow 2)).sqrt (Real.sqrt_pos.mp hm).ne'
  have hU (i : Fin 3) := (contDiff_apply ℝ ℝ i).contDiffAt.div hH hh.ne'
  have hT := hH.div hM hm.ne'
  have hN := (contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffAt.div hM hm.ne'
  have hD : 0<2*(1+horizontal p/magnitude p) := by positivity
  have hden := (contDiffAt_const.mul (contDiffAt_const.add hT)).sqrt hD.ne'
  unfold lift normalized
  apply (hden.inv (Real.sqrt_pos.mpr hD).ne').smul
  apply ContDiffAt.mul
  · exact quat_smoothAt (contDiffAt_const.add hT) (hN.mul (hU 1)) (hN.mul (hU 0)).neg contDiffAt_const
  · exact quat_smoothAt ((contDiffAt_const.add (hU 0)).div_const 2) ((hU 1).div_const 2)
      ((contDiffAt_const.sub (hU 0)).div_const 2) ((hU 1).div_const 2)

end Ricci5.Kummer.PeriodFrame
