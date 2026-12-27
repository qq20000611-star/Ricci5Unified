import Ricci5.PeriodicHeat

/-! Exact terminal jet interpolation for the even circle heat equation. The
triangular system is solved successively in powers of cos z - cos a. All
fields below are finite combinations of the explicit periodic heat modes. -/

noncomputable section
open scoped ContDiff
namespace Ricci5.CircleHeat

private theorem vanishing_power_jet {q f : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : q a = 0) (n j : ℕ) (hj : j ≤ n) :
    iteratedDeriv j (fun x => q x ^ n * f x) a =
      if j = n then n.factorial * (deriv q a)^n * f a else 0 := by
  induction n generalizing j f with
  | zero =>
    have := Nat.eq_zero_of_le_zero hj
    subst j
    simp
  | succ n ih =>
    cases j with
    | zero => simp [ha]
    | succ j =>
      let b := fun x => ((n:ℝ)+1)*deriv q x*f x + q x*deriv f x
      have hq' : ContDiff ℝ ∞ (deriv q) := hq.deriv'
      have hf' : ContDiff ℝ ∞ (deriv f) := hf.deriv'
      have hb : ContDiff ℝ ∞ b := ((contDiff_const.mul hq').mul hf).add (hq.mul hf')
      have hd : deriv (fun x => q x^(n+1)*f x) = fun x => q x ^ n * b x := by
        funext x
        have h := (((hq.differentiable (by simp) x).hasDerivAt.pow (n+1)).mul
          (hf.differentiable (by simp) x).hasDerivAt).deriv
        change deriv (q^(n+1)*f) x = _
        rw [h]
        change ((n+1:ℕ):ℝ)*q x^(n+1-1)*deriv q x*f x + q x^(n+1)*deriv f x = q x^n * b x
        dsimp [b]
        simp only [Nat.cast_succ, pow_succ]
        ring
      rw [iteratedDeriv_succ', hd, ih hb j (by omega)]
      by_cases h : j = n
      · subst j
        simp [b, ha, Nat.factorial_succ, pow_succ]
        ring
      · simp [h]

/-- The diagonal in the terminal interpolation matrix is n!(-sin a)^n. -/
theorem terminal_jet {a : ℝ} (n j : ℕ) (hj : j ≤ n) :
    jet (Real.cos a) n 0 j 0 a =
      if j = n then n.factorial * (-Real.sin a)^n else 0 := by
  have hx : jet (Real.cos a) n 0 0 0 = fun x => (Real.cos x-Real.cos a)^n * (1:ℝ) := by
    funext x
    simp [terminal]
  have h := congrFun (space_iterate (Real.cos a) n 0 0 j 0) a
  rw [zero_add, hx] at h
  rw [← h, vanishing_power_jet (Real.contDiff_cos.sub contDiff_const) contDiff_const
    (show Real.cos a-Real.cos a=0 by ring) n j hj]
  simp only [mul_one]
  have hd : deriv (fun x => Real.cos x-Real.cos a) a = -Real.sin a :=
    ((Real.hasDerivAt_cos a).sub_const _).deriv
  rw [hd]

/-- Coefficients are stored in decreasing powers, from degree length - 1 to zero. -/
def series (c : ℝ) : List ℝ → ℕ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | b::bs, j, s, z => b * jet c bs.length 0 j s z + series c bs j s z

theorem series_smooth (c : ℝ) (bs : List ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => series c bs j p.1 p.2) := by
  induction bs with
  | nil => exact contDiff_const
  | cons b bs ih => exact (contDiff_const.mul (jet_smooth c bs.length 0 j)).add ih

theorem series_space (c : ℝ) (bs : List ℝ) (j : ℕ) (s z : ℝ) :
    HasDerivAt (series c bs j s) (series c bs (j+1) s z) z := by
  induction bs with
  | nil => exact hasDerivAt_const _ _
  | cons b bs ih => exact ((jet_space c bs.length 0 j s z).const_mul b).add ih

theorem series_time (c : ℝ) (bs : List ℝ) (j : ℕ) (s z : ℝ) :
    HasDerivAt (fun u => series c bs j u z) (series c bs (j+2) s z) s := by
  induction bs with
  | nil => exact hasDerivAt_const _ _
  | cons b bs ih => exact ((jet_time c bs.length 0 j s z).const_mul b).add ih

theorem series_space_iterate (c : ℝ) (bs : List ℝ) (j b : ℕ) (s : ℝ) :
    iteratedDeriv b (series c bs j s) = series c bs (j+b) s := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun z => (series_space c bs (j+b) s z).deriv

theorem series_mixed_jet (c : ℝ) (bs : List ℝ) (j l : ℕ) (s z : ℝ) :
    iteratedDeriv l (fun u => iteratedDeriv j (series c bs 0 u) z) s =
      series c bs (j+2*l) s z := by
  simp_rw [series_space_iterate, zero_add]
  induction l generalizing s with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ, funext ih]
    rw [show j+2*(l+1) = (j+2*l)+2 by omega]
    exact (series_time c bs (j+2*l) s z).deriv

theorem series_heat (c : ℝ) (bs : List ℝ) (s z : ℝ) :
    deriv (fun u => series c bs 0 u z) s = iteratedDeriv 2 (series c bs 0 s) z := by
  rw [(series_time c bs 0 s z).deriv, series_space_iterate]

theorem series_even (c : ℝ) (bs : List ℝ) (s z : ℝ) :
    series c bs 0 s (-z) = series c bs 0 s z := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [series, even, ih]

theorem series_periodic (c : ℝ) (bs : List ℝ) (s : ℝ) :
    Function.Periodic (series c bs 0 s) (2*Real.pi) := by
  induction bs with
  | nil => exact fun _ => rfl
  | cons b bs ih => exact fun z => by simp only [series, periodic c bs.length 0 s z, ih z]

private theorem interpolate {a : ℝ} (ha : Real.sin a ≠ 0) (v : ℕ → ℝ) (N : ℕ) :
    ∃ bs : List ℝ, bs.length = N ∧ ∀ j < N, series (Real.cos a) bs j 0 a = v j := by
  induction N with
  | zero => exact ⟨[], rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨bs,hlen,hold⟩ := ih
    let d : ℝ := n.factorial * (-Real.sin a)^n
    have hd : d ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
      (pow_ne_zero _ (neg_ne_zero.mpr ha))
    let b := (v n-series (Real.cos a) bs n 0 a)/d
    refine ⟨b::bs, by simp [hlen], ?_⟩
    intro j hj
    simp only [series, hlen, terminal_jet n j (by omega)]
    by_cases h : j = n
    · subst j
      rw [if_pos (rfl : n = n)]
      change (v n-series _ bs n 0 a)/d*d + series _ bs n 0 a = v n
      rw [div_mul_cancel₀ _ hd]
      ring
    · simp [h, hold j (by omega)]

/-- Uniqueness within the specified finite cosine space, with coefficients
ordered as in the construction. -/
theorem interpolation_unique {a : ℝ} (ha : Real.sin a ≠ 0) (bs ds : List ℝ)
    (length_eq : bs.length = ds.length)
    (same : ∀ j < bs.length, series (Real.cos a) bs j 0 a = series (Real.cos a) ds j 0 a) :
    bs = ds := by
  induction bs generalizing ds with
  | nil => simpa using length_eq.symm
  | cons b bs ih =>
    cases ds with
    | nil => simp at length_eq
    | cons d ds =>
      have len : bs.length = ds.length := Nat.succ.inj length_eq
      have ht : bs = ds := ih ds len (by
        intro j hj
        have h := same j (by simp; omega)
        simp only [series, ← len, terminal_jet bs.length j hj.le, if_neg hj.ne,
          mul_zero, zero_add] at h
        exact h)
      subst ds
      have h := same bs.length (by simp)
      simp only [series, terminal_jet bs.length bs.length le_rfl, if_true,
        add_left_inj] at h
      have hdiag : (bs.length.factorial:ℝ) * (-Real.sin a)^bs.length ≠ 0 :=
        mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero bs.length) (pow_ne_zero _ (neg_ne_zero.mpr ha))
      exact congrArg (· :: bs) (mul_right_cancel₀ hdiag h)

private theorem reflected_series_jet (c : ℝ) (bs : List ℝ) (j : ℕ) (s a : ℝ) :
    series c bs j s (-a) = (-1:ℝ)^j * series c bs j s a := by
  have h := iteratedDeriv_comp_neg j (series c bs 0 s) (-a)
  have he : (fun x => series c bs 0 s (-x)) = series c bs 0 s :=
    funext fun x => series_even c bs s x
  simpa only [he, neg_neg, smul_eq_mul, series_space_iterate, zero_add] using h

/-- Any k+1 prescribed spatial derivatives at the first event are attained
by one smooth periodic finite cosine solution. At the reflected event every
mixed derivative of parabolic degree at most k is also determined. -/
theorem mirror_interpolation {a : ℝ} (ha : Real.sin a ≠ 0) (k : ℕ) (v : ℕ → ℝ) :
    ∃ bs : List ℝ, bs.length = k+1 ∧
      ∀ j l : ℕ, j+2*l ≤ k →
        iteratedDeriv l (fun s => iteratedDeriv j (series (Real.cos a) bs 0 s) a) 0 =
          v (j+2*l) ∧
        iteratedDeriv l (fun s => iteratedDeriv j (series (Real.cos a) bs 0 s) (-a)) 0 =
          (-1:ℝ)^j * v (j+2*l) := by
  obtain ⟨bs, hlen, h⟩ := interpolate ha v (k+1)
  refine ⟨bs,hlen,?_⟩
  intro j l hj
  rw [series_mixed_jet, series_mixed_jet, reflected_series_jet, h _ (by omega)]
  simp [pow_add, pow_mul]

end Ricci5.CircleHeat
