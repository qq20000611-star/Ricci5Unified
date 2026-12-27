import Ricci5.PeriodicCapScale
import Ricci5.KummerMovingCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The moving Dirichlet radius is the prescribed power of the actual
two-mode heat seed. Its logarithmic slope is computed before taking any
boundary limit. -/
noncomputable section
open Set Function
namespace Ricci5.CircleHeat

private def centeredJets (n j : ℕ) (a : ℝ) : CaloricJets where
  val k s x := jet 0 n 0 (j+k) s (a+x)
  continuous k := (jet_smooth 0 _ 0 _).continuous.comp
    (continuous_fst.prodMk (continuous_const.add continuous_snd))
  space k s x := by
    simpa only [Nat.add_assoc,Function.comp_def,id_eq,mul_one] using
      (jet_space 0 n 0 (j+k) s (a+x)).comp x ((hasDerivAt_id x).const_add a)
  time k s x := by simpa only [Nat.add_assoc] using jet_time 0 n 0 (j+k) s (a+x)

/-- Spatial and time jets at either zero of the terminal cosine, on the
whole backward box. Each time derivative counts as two spatial ones. -/
theorem event_jet_bound (n j : ℕ) (a : ℝ) (ha : Real.cos a=0) :
    ∃ C : ℝ, 0≤C ∧ ∀ r s x : ℝ, 0<r → r≤1 → |s|≤r^2 → |x|≤r →
      |jet 0 n 0 j s (a+x)|≤C*r^(n-j) := by
  have van (k : ℕ) (hk : k<n-j) : (centeredJets n j a).val k 0 0=0 := by
    have lt : j+k<n := by omega
    simpa [centeredJets,ha,lt.ne] using terminal_jet (a:=a) n (j+k) lt.le
  simpa [centeredJets] using CaloricJets.vanishing_bound (n-j) (centeredJets n j a) van

def tubePower : ℝ := 21/50

def tubeRadius (m : ℕ) (lam s z : ℝ) := (seedRadius m lam s z)^tubePower

private def pairSquare (n : ℕ) (s z : ℝ) :=
  (jet 0 n 0 0 s z)^2+(jet 0 (n+1) 0 0 s z)^2

private theorem tubeRadius_formula (m : ℕ) {lam : ℝ} (hlam : 0≤lam) (s z : ℝ) :
    tubeRadius m lam s z=lam^tubePower*(pairSquare (2*m) s z)^(tubePower/4) := by
  have hF : 0≤pairSquare (2*m) s z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  change (lam*Real.sqrt (Real.sqrt (pairSquare (2*m) s z)))^tubePower=_
  rw [Real.mul_rpow hlam (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ←Real.rpow_mul hF,←Real.rpow_mul hF]
  congr 2
  ring

private theorem pair_power_derivative {u v : ℝ → ℝ} {u' v' x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) (H : 0<(u x)^2+(v x)^2)
    (K p : ℝ) :
    HasDerivAt (fun z => K*((u z)^2+(v z)^2)^p)
      ((K*((u x)^2+(v x)^2)^p)*(2*p)*((u x*u'+v x*v')/((u x)^2+(v x)^2))) x := by
  have h := ((((hu.pow 2).add (hv.pow 2)).rpow_const (p:=p) (Or.inl H.ne')).const_mul K)
  convert h using 1
  simp only [Pi.add_apply,Pi.pow_apply] at *
  rw [Real.rpow_sub_one H.ne']
  norm_num
  ring

private theorem pair_ratio_bound (u v du dv : ℝ) (h : 0<u^2+v^2) :
    |(u*du+v*dv)/(u^2+v^2)|≤(|du|+|dv|)/Real.sqrt (u^2+v^2) := by
  let N := Real.sqrt (u^2+v^2)
  have hn : 0<N := Real.sqrt_pos.mpr h
  have hs : N^2=u^2+v^2 := Real.sq_sqrt h.le
  have U : |u|≤N := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg v])
  have V : |v|≤N := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg u])
  rw [abs_div,abs_of_pos h]
  apply (div_le_div_iff₀ h hn).mpr
  calc
    |u*du+v*dv| *N ≤ (N*|du|+N*|dv|)*N := by
      apply mul_le_mul_of_nonneg_right _ hn.le
      apply (abs_add_le _ _).trans
      simp only [abs_mul]
      gcongr
    _ = (|du|+|dv|)*(u^2+v^2) := by rw [←hs]; ring

def jetPairSize (n j : ℕ) (s z : ℝ) := |jet 0 n 0 j s z|+|jet 0 (n+1) 0 j s z|

theorem tube_derivative_bound (m : ℕ) {lam s z : ℝ} (hlam : 0<lam)
    (hpos : 0<seedNorm (2*m) s z) :
    |deriv (tubeRadius m lam s) z| ≤ tubeRadius m lam s z*(tubePower/2)*
        (jetPairSize (2*m) 1 s z/seedNorm (2*m) s z) ∧
    |deriv (fun t => tubeRadius m lam t z) s| ≤ tubeRadius m lam s z*(tubePower/2)*
        (jetPairSize (2*m) 2 s z/seedNorm (2*m) s z) := by
  let n := 2*m
  have H : 0<pairSquare n s z := Real.sqrt_pos.mp hpos
  let K := lam^tubePower
  let p := tubePower/4
  have pos : 0≤tubeRadius m lam s z := by
    rw [tubeRadius_formula _ hlam.le]
    exact mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg H.le _)
  have bound (j : ℕ) : |(tubeRadius m lam s z)*(2*p)*
      ((jet 0 n 0 0 s z*jet 0 n 0 j s z+jet 0 (n+1) 0 0 s z*jet 0 (n+1) 0 j s z)/pairSquare n s z)| ≤
      tubeRadius m lam s z*(tubePower/2)*(jetPairSize n j s z/seedNorm n s z) := by
    have e : 2*p=tubePower/2 := by dsimp [p]; ring
    rw [e,abs_mul,abs_of_nonneg (mul_nonneg pos (by norm_num [tubePower]))]
    exact mul_le_mul_of_nonneg_left (pair_ratio_bound _ _ _ _ H) (mul_nonneg pos (by norm_num [tubePower]))
  have hz := (pair_power_derivative (jet_space 0 n 0 0 s z) (jet_space 0 (n+1) 0 0 s z) H K p).deriv
  have ht := (pair_power_derivative (jet_time 0 n 0 0 s z) (jet_time 0 (n+1) 0 0 s z) H K p).deriv
  have rep (s z : ℝ) := tubeRadius_formula m hlam.le s z
  constructor
  · rw [show tubeRadius m lam s = fun x => K*(pairSquare n s x)^p from funext (rep s)]
    exact hz ▸ (by simpa only [rep,K,p,n,pairSquare,Nat.zero_add] using bound 1)
  · rw [show (fun t => tubeRadius m lam t z) = fun t => K*(pairSquare n t z)^p from funext (fun t => rep t z)]
    exact ht ▸ (by simpa only [rep,K,p,n,pairSquare,Nat.zero_add] using bound 2)

end Ricci5.CircleHeat
