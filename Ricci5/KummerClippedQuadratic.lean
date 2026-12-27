import Ricci5.KummerHessianEnergy
import Mathlib.Algebra.QuadraticDiscriminant

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A globally Lipschitz truncation of the determinant in the intrinsic
Hermitian Hessian norm. On the ball of truncation it agrees with the
original nonlinear term, pointwise on the compact K3. -/
noncomputable section
open Set Metric
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric RealGeometry

def hessianPair (P : BackgroundScale) (f g : Resolved → ℝ) (y : Resolved) :=
  mongeLinear P f y*mongeLinear P g y-mixedDensity P f g y

theorem hessianEnergy_nonneg (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (y : Resolved) : 0≤hessianEnergy P f y :=
  (mul_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg _)).trans (quadratic_le_hessianEnergy P hf y)

theorem hessianEnergy_combine (P : BackgroundScale) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) g)
    (s t : ℝ) (y : Resolved) : hessianEnergy P (fun z => s*f z+t*g z) y=
      s^2*hessianEnergy P f y+2*s*t*hessianPair P f g y+t^2*hessianEnergy P g y := by
  unfold hessianEnergy hessianPair
  rw [mongeLinear_combine P hf hg,monge_two_potentials P hf hg]; ring

def clippedDensity (P : BackgroundScale) (η : ℝ) (f : Resolved → ℝ) (y : Resolved) :=
  Radial.cutoff (hessianEnergy P f y/η^2)*mongeDensity P f 0 y

theorem clippedDensity_exact (P : BackgroundScale) {η : ℝ} (hη : 0<η) (f : Resolved → ℝ) (y : Resolved)
    (inside : hessianEnergy P f y≤η^2) : clippedDensity P η f y=mongeDensity P f 0 y := by
  rw [clippedDensity,Radial.cutoff_inner ((div_le_one (sq_pos_of_pos hη)).mpr inside),one_mul]

private theorem slope_bounds {q b c e v w : ℝ} (hw : 0≤w)
    (shape : ∀ t : ℝ, 2*|q+b*t+c*t^2|≤e+v*t+w*t^2) :
    let N := Real.sqrt e*Real.sqrt w
    0≤e ∧ |b|≤N ∧ |v|≤2*N := by
  have e0 : 0≤e := by have z := shape 0; simp at z; linarith [abs_nonneg q]
  have be := discrim_le_zero (a:=w) (b:= -(2*b)) (c:=e) (fun t => by
    have upper := (mul_le_mul_of_nonneg_left (le_abs_self (q+b*t+c*t^2)) (by norm_num : (0:ℝ)≤2)).trans (shape t)
    have lower := (mul_le_mul_of_nonneg_left (neg_le_abs (q+b*(-t)+c*(-t)^2)) (by norm_num : (0:ℝ)≤2)).trans (shape (-t))
    linarith only [upper,lower])
  have ve := discrim_le_zero (a:=w) (b:=v) (c:=e) (fun t => by
    have z := (mul_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg _)).trans (shape t)
    linarith only [z])
  have ns : (Real.sqrt e*Real.sqrt w)^2=e*w := by rw [mul_pow,Real.sq_sqrt e0,Real.sq_sqrt hw]
  have bn := sq_abs b
  have vn := sq_abs v
  dsimp only [discrim] at be ve
  refine ⟨e0,(sq_le_sq₀ (abs_nonneg b) (by positivity)).mp ?_,
    (sq_le_sq₀ (abs_nonneg v) (by positivity)).mp ?_⟩
  · rw [ns,bn]; linarith only [be]
  · rw [vn,mul_pow,ns]; linarith only [ve]

/-- The bound follows on a line of Hessians solely from the determinant
and energy quadratics and positivity for all real parameters. -/
theorem clipped_quadratic_segment {η q b c e v w : ℝ} (hη : 0<η) (hw : 0≤w)
    (shape : ∀ t : ℝ, 2*|q+b*t+c*t^2|≤e+v*t+w*t^2) :
    |Radial.cutoff ((e+v+w)/η^2)*(q+b+c)-Radial.cutoff (e/η^2)*q|≤
      (2+4*cutoffDerivativeBound)*η*Real.sqrt w := by
  let Q (s : ℝ) := q+b*s+c*s^2
  let E (s : ℝ) := e+v*s+w*s^2
  let F (s : ℝ) := Radial.cutoff (E s/η^2)*Q s
  let K := (2+4*cutoffDerivativeBound)*η*Real.sqrt w
  have hM := cutoffDerivativeBound_spec.1
  have pos := sq_pos_of_pos hη
  have each (s : ℝ) : DifferentiableAt ℝ F s ∧ |deriv F s|≤K := by
    have D (x y z : ℝ) : HasDerivAt (fun t : ℝ => x+y*t+z*t^2) (y+2*z*s) s := by
      have dh := ((hasDerivAt_const s x).add ((hasDerivAt_id s).const_mul y)).add (((hasDerivAt_id s).pow 2).const_mul z)
      apply dh.congr_deriv
      dsimp; ring
    have cut := Radial.cutoff_smooth.differentiable (by simp) (E s/η^2)
    have H := (cut.hasDerivAt.comp s ((D e v w).div_const (η^2))).mul (D q b c)
    change HasDerivAt F (deriv Radial.cutoff (E s/η^2)*((v+2*w*s)/η^2)*Q s+
      Radial.cutoff (E s/η^2)*(b+2*c*s)) s at H
    refine ⟨H.differentiableAt,?_⟩
    rw [H.deriv]
    by_cases outside : 2<E s/η^2
    · rw [Radial.cutoff_outer outside.le,Radial.deriv_cutoff_outer outside]
      simp only [zero_mul,add_zero,abs_zero]; dsimp [K]; positivity
    have ev : E s≤2*η^2 := (div_le_iff₀ pos).mp (le_of_not_gt outside)
    have recentered (t : ℝ) : 2*|Q s+(b+2*c*s)*t+c*t^2|≤E s+(v+2*w*s)*t+w*t^2 := by
      have eqQ : Q s+(b+2*c*s)*t+c*t^2=Q (s+t) := by dsimp [Q]; ring
      have eqE : E s+(v+2*w*s)*t+w*t^2=E (s+t) := by dsimp [E]; ring
      rw [eqQ,eqE]; exact shape _
    obtain ⟨es,bs,vs⟩ := slope_bounds hw recentered
    have root : Real.sqrt (E s)≤2*η := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith [sq_nonneg η]⟩
    have normq : |Q s|≤η^2 := by linarith only [shape s,ev]
    have quot : |Q s|/η^2≤1 := (div_le_one pos).mpr normq
    have V : |v+2*w*s|≤4*η*Real.sqrt w := by
      calc
        _ ≤ 2*(Real.sqrt (E s)*Real.sqrt w) := vs
        _ ≤ 2*((2*η)*Real.sqrt w) := by gcongr
        _ = _ := by ring
    have B : |b+2*c*s|≤2*η*Real.sqrt w :=
      bs.trans (mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg _))
    have am := cutoffDerivativeBound_spec.2 (E s/η^2)
    have ac : |Radial.cutoff (E s/η^2)|≤1 := by rw [abs_of_nonneg (Radial.cutoff_nonneg _)]; exact Radial.cutoff_le_one _
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_div,abs_of_pos pos]
    calc
      _ = |deriv Radial.cutoff (E s/η^2)| * |v+2*w*s| * (|Q s|/η^2)+|Radial.cutoff (E s/η^2)| * |b+2*c*s| := by ring
      _ ≤ cutoffDerivativeBound*(4*η*Real.sqrt w)*1+1*(2*η*Real.sqrt w) :=
        add_le_add (mul_le_mul (mul_le_mul am V (abs_nonneg _) hM) quot (div_nonneg (abs_nonneg _) pos.le) (by positivity))
          (mul_le_mul ac B (abs_nonneg _) zero_le_one)
      _ = _ := by dsimp [K]; ring
  have lip := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (each s).1) (fun s _ => (each s).2) (mem_univ (0:ℝ)) (mem_univ (1:ℝ))
  simpa [F,E,Q,K,Real.norm_eq_abs] using lip

/-- The clipped determinant is Lipschitz in the actual Hermitian Hessian
of the difference. All constants are independent of the Kummer parameters. -/
theorem clippedDensity_difference (P : BackgroundScale) {η : ℝ} (hη : 0<η)
    {f g : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f)
    (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) g) (y : Resolved) :
    |clippedDensity P η g y-clippedDensity P η f y| ≤
      (2+4*cutoffDerivativeBound)*η*Real.sqrt (hessianEnergy P (fun z => g z-f z) y) := by
  let u := fun z => g z-f z
  have hu : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) u := hg.sub hf
  let path := fun (t : ℝ) (z : Resolved) => 1*f z+t*u z
  have smooth (t : ℝ) : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (path t) :=
    ((show ContDiff ℝ (⊤:ℕ∞) (fun x : ℝ => 1*x) by fun_prop).contMDiff.comp hf).add
      ((show ContDiff ℝ (⊤:ℕ∞) (fun x : ℝ => t*x) by fun_prop).contMDiff.comp hu)
  let q := mongeDensity P f 0 y
  let b := mixedDensity P f u y
  let c := mongeDensity P u 0 y
  let e := hessianEnergy P f y
  let v := 2*hessianPair P f u y
  let w := hessianEnergy P u y
  have Q (t : ℝ) : mongeDensity P (path t) 0 y=q+b*t+c*t^2 := by
    dsimp only [path,q,b,c]; rw [monge_two_potentials P hf hu]; ring
  have E (t : ℝ) : hessianEnergy P (path t) y=e+v*t+w*t^2 := by
    dsimp only [path,e,v,w]; rw [hessianEnergy_combine P hf hu]; ring
  have bound := clipped_quadratic_segment hη (hessianEnergy_nonneg P hu y)
    (fun t => by rw [←Q t,←E t]; exact quadratic_le_hessianEnergy P (smooth t) y)
  have atOne : path 1=g := by funext z; dsimp [path,u]; ring
  have q1 : mongeDensity P g 0 y=q+b+c := by simpa only [atOne,mul_one,one_pow] using Q 1
  have e1 : hessianEnergy P g y=e+v+w := by simpa only [atOne,mul_one,one_pow] using E 1
  change |Radial.cutoff (hessianEnergy P g y/η^2)*mongeDensity P g 0 y-Radial.cutoff (e/η^2)*q|≤_
  rw [e1,q1]; exact bound

end Ricci5.Kummer.Forms
