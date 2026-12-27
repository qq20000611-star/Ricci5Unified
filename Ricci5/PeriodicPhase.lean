import Ricci5.MirrorJets
import Ricci5.ParabolicVanishing
import Ricci5.PhaseScale

/-! Quantitative two-sided bounds for the actual periodic seed at the two
events ±π/2. Reflection about either point gives the extra vanishing order
needed to compare the two heat modes uniformly in every parabolic direction. -/

noncomputable section
open Set Polynomial
open scoped ContDiff
namespace Ricci5.CircleHeat

private def polyJet : ℕ → ℕ → ℝ → ℝ → ℝ
  | n, 0, s, x => (heatPoly s n).eval x
  | 0, _+1, _, _ => 0
  | n+1, j+1, s, x => ((n:ℝ)+1)*polyJet n j s x

private theorem poly_base (n : ℕ) (s x : ℝ) : polyJet n 0 s x = (heatPoly s n).eval x := by
  cases n <;> rfl

private theorem poly_space (n j : ℕ) (s x : ℝ) :
    HasDerivAt (polyJet n j s) (polyJet n (j+1) s x) x := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => simpa [polyJet] using (hasDerivAt_const x (1:ℝ))
    | succ n =>
      simpa [polyJet, derivative_heatPoly] using (heatPoly s (n+1)).hasDerivAt x
  | succ j ih =>
    cases n with
    | zero => exact hasDerivAt_const _ _
    | succ n => exact (ih n).const_mul _

private theorem poly_time (n j : ℕ) (s x : ℝ) :
    HasDerivAt (fun u => polyJet n j u x) (polyJet n (j+2) s x) s := by
  induction j generalizing n with
  | zero =>
    have h₁ : deriv (polyJet n 0 s) = polyJet n 1 s := funext fun y => (poly_space n 0 s y).deriv
    have h₂ := (poly_space n 1 s x).deriv
    rw [← h₁] at h₂
    have hp : polyJet n 0 s = fun y => (heatPoly s n).eval y := funext (poly_base n s)
    rw [hp] at h₂
    have hpoly : deriv (fun y => (heatPoly s n).eval y) =
        fun y => (derivative (heatPoly s n)).eval y := funext (fun y => (heatPoly s n).deriv (x := y))
    rw [hpoly, Polynomial.deriv] at h₂
    simp only [poly_base, zero_add]
    exact h₂ ▸ heatPoly_time_derivative n x s
  | succ j ih =>
    cases n with
    | zero => exact hasDerivAt_const _ _
    | succ n => exact (ih n).const_mul _

private theorem poly_continuous (n j : ℕ) :
    Continuous (fun p : ℝ × ℝ => polyJet n j p.1 p.2) := by
  induction j generalizing n with
  | zero =>
    simp only [poly_base]
    induction n using Nat.twoStepInduction with
    | zero => simpa using (continuous_const : Continuous (fun _ : ℝ × ℝ => (1:ℝ)))
    | one => simpa [heatPoly_succ] using (continuous_snd : Continuous (fun p : ℝ × ℝ => p.2))
    | more n h₀ h₁ => simp_rw [heatPoly_two_step]; fun_prop
  | succ j ih =>
    cases n with
    | zero => exact continuous_const
    | succ n => exact continuous_const.mul (ih n)

private theorem poly_jet_origin (n j : ℕ) :
    polyJet n j 0 0 = if j = n then (n.factorial:ℝ) else 0 := by
  induction j generalizing n with
  | zero =>
    cases n <;> simp [polyJet, heatPoly_initial]
  | succ j ih =>
    cases n with
    | zero => simp [polyJet]
    | succ n =>
      simp only [polyJet, ih, Nat.succ.injEq]
      split_ifs with h
      · simp [Nat.factorial_succ]
      · simp

private theorem extra_terminal_jet (n : ℕ) : jet 0 n 0 (n+1) 0 (Real.pi/2) = 0 := by
  let a := Real.pi/2
  let f := jet 0 n 0 0 0
  let u := fun x : ℝ => f (a+x)
  have hu (x : ℝ) : u x = (-Real.sin x)^n := by
    simp [u, f, a, terminal, add_comm (Real.pi/2), Real.cos_add_pi_div_two]
  have he : (fun x => u (-x)) = fun x => (-1:ℝ)^n * u x := by
    ext x
    rw [hu, hu, Real.sin_neg, neg_neg, ← mul_pow]
    congr 1
    ring
  have hsm : ContDiff ℝ ∞ u := by
    rw [funext hu]
    fun_prop
  have h := congrArg (fun g : ℝ → ℝ => iteratedDeriv (n+1) g 0) he
  change iteratedDeriv (n+1) (fun x => u (-x)) 0 = iteratedDeriv (n+1) (fun x => (-1:ℝ)^n*u x) 0 at h
  rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, iteratedDeriv_const_mul ((-1:ℝ)^n)
    ((contDiff_infty.mp hsm (n+1)).contDiffAt), pow_succ (-1:ℝ) n] at h
  have hn : (-1:ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hz : iteratedDeriv (n+1) u 0 = 0 := by
    apply (mul_eq_zero.mp (show (-1:ℝ)^n * iteratedDeriv (n+1) u 0 = 0 by linarith)).resolve_left hn
  simpa [u, f, a, iteratedDeriv_comp_const_add, space_iterate] using hz

private def remainderJets (n : ℕ) : CaloricJets where
  val j s x := jet 0 n 0 j s (Real.pi/2+x) - (-1:ℝ)^n * polyJet n j s x
  continuous j :=
    ((jet_smooth 0 n 0 j).continuous.comp
      (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub
      (continuous_const.mul (poly_continuous n j))
  space j s x := by
    have h := (jet_space 0 n 0 j s (Real.pi/2+x)).comp x ((hasDerivAt_id x).const_add (Real.pi/2))
    simpa only [Function.comp_def, Pi.sub_def, id_eq, mul_one] using h.sub ((poly_space n j s x).const_mul ((-1:ℝ)^n))
  time j s x := (jet_time 0 n 0 j s (Real.pi/2+x)).sub ((poly_time n j s x).const_mul _)

private theorem remainder_zero (n j : ℕ) (hj : j < n+2) :
    (remainderJets n).val j 0 0 = 0 := by
  change jet 0 n 0 j 0 (Real.pi/2+0) - (-1:ℝ)^n * polyJet n j 0 0 = 0
  rw [add_zero, poly_jet_origin]
  by_cases h : j ≤ n
  · have ht := terminal_jet (a := Real.pi/2) n j h
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at ht
    rw [ht]
    split_ifs <;> ring
  · have he : j = n+1 := by omega
    subst j
    simp [extra_terminal_jet]

/-- Remainder of the periodic heat solution after subtracting the signed
homogeneous heat polynomial, uniformly in space and time on the box. -/
theorem periodic_seed_taylor (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s x : ℝ, 0 < r → r ≤ 1 → |s| ≤ r^2 → |x| ≤ r →
      |jet 0 n 0 0 s (Real.pi/2+x) - (-1:ℝ)^n * (heatPoly s n).eval x| ≤ C*r^(n+2) := by
  simpa only [remainderJets, poly_base] using
    CaloricJets.vanishing_bound (n+2) (remainderJets n) (remainder_zero n)

end Ricci5.CircleHeat
