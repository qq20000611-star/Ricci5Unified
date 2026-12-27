import Ricci5.KummerA5Integrable

/-! # Signed reflection of each differentiated packet and cancellation at both events -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {c h r : ℝ} {b : Pattern} {u : Point}
  {f : Fn} {V : Chain}

theorem history_flip (a : evenOn p f) (u : Point) (h x : ℝ) :
    history p f (flip u) h (-x) = history p f u h x := by
  let y : Point := (u.1-h,u.2-Real.sqrt (p.a*h)*x)
  have e : p.strip.indicator f (flip y) = p.strip.indicator f y := by
    by_cases s : y ∈ p.strip
    · rw [indicator_of_mem (flip_mem.mpr s),indicator_of_mem s,a _ s]
    rw [indicator_of_notMem (mt flip_mem.mp s),indicator_of_notMem s]
  have d : -u.2-Real.sqrt (p.a*h)*(-x) = -(u.2-Real.sqrt (p.a*h)*x) := by ring
  simp only [history,flip,d]; exact e

theorem marginal_flip (a : evenOn p f) (u : Point) (h : ℝ) :
    marginalHeat p f (flip u) h = marginalHeat p f u h := by
  unfold marginalHeat
  rw [←integral_neg_eq_self (fun x => bell x * history p f (flip u) h x)]
  simp only [history_flip a,bell,neg_sq]

theorem axial_sign (d : ∀ j, Spatial p (V j) (V (j+1))) (a : evenOn p (V 0))
    (j : ℕ) : ∀ u ∈ p.strip, V j (flip u) = (-1:ℝ)^j * V j u := by
  induction j with
  | zero => simp only [pow_zero,one_mul]; exact a
  | succ j ih =>
    rintro ⟨t,x⟩ g
    have e : (fun y => V j (t,-y)) = (fun y => (-1:ℝ)^j * V j (t,y)) :=
      funext fun y => ih (t,y) g
    have d₁ : HasDerivAt (fun y => V j (t,-y)) (V (j+1) (t,-x)*(-1)) x :=
      (d j t g (-x)).comp x (hasDerivAt_id' x).neg
    rw [e] at d₁
    have i := d₁.unique ((d j t g x).const_mul ((-1:ℝ)^j))
    simp only [flip,pow_succ]; linarith

theorem Tempered.wave_sign (z : Tempered (lifted p f)) (a : evenOn p f)
    (d : 0 < r) (j : ℕ) (m : u ∈ p.strip) :
    wave p f r j (flip u) = (-1:ℝ)^j * wave p f r j u := by
  apply axial_sign (V:=wave p f r) (fun j t _ x => z.wave_space d j t x) _ j _ m
  intro v _
  rw [←(z.profile_int d _).2,←(z.profile_int d _).2]
  simp_rw [profile,marginal_flip a]

theorem Tempered.flow_sign (z : Tempered (lifted p f)) (a : evenOn p f)
    (j : ℕ) (m : u ∈ p.strip) :
    flow p f j (flip u) = (-1:ℝ)^j * flow p f j u := by
  unfold flow
  simp_rw [z.wave_sign a (AxisHeat.scale_pos p.base_pos _) j m,tsum_mul_left]

theorem mirror_cancel (a : Tempered (lifted p f)) (s : b.Sym p f) (e : b.atEvent c) :
    Cancels p c f (homogeneous p b f) := by
  by_cases t : b = .one
  · subst b; rw [e.one_zero]; exact homogeneous_cancel p .one f
  rcases e with rfl|rfl
  · exact homogeneous_cancel _ _ _
  intro j l
  have m : event p b.center ∈ p.strip := p.last
  have y := fourier_smooth p b (adjustment p b f)
  have g := axial_sign (V:=homogeneous p b f) (fun i t _ x => y.space i t x)
    (fourier_sym p b _ t) j _ m
  change flow p f j (flip (event p b.center)) +
    homogeneous p b f j (flip (event p b.center)) = 0
  rw [a.flow_sign (s t) j m,g,←mul_add]
  exact mul_eq_zero_of_right _ (homogeneous_cancel p b f j l)

end Ricci5.Kummer.Terminal
