import Ricci5.KummerA5PeriodTrace

/-! # The full weak-data assertion of A5 directly for a periodic L¹ class -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

structure WeakTaylor (p : Params) (f : Fn) (η C : ℝ) : Prop where
  integrable : ∀ i ≤ p.k, IntegrableOn (periodSource p f (event p 0) i) (turn (Ico p.t₀ p.T))
  initial : (fun x => periodJet p f (p.t₀,x) 0 + circleCorrection p f 0 (p.t₀,x)) ∈
    modes p .one
  mixed : MixedZero p 0 (expansion p 0 (circleMoments p f) 0) (circleCorrection p f 0)
  size : ‖circleAdjustment p f‖ ≤ C
  near : ∀ u ∈ p.strip, p.ρ 0 u < η → ∀ j ≤ 1,
    IntegrableOn (periodSource p f u j) (turn (prior p u)) ∧
    |periodJet p f u j - expansion p 0 (circleMoments p f) j u| ≤ C * p.ρ 0 u^(p.w-j) ∧
    |periodJet p f u j + circleCorrection p f j u| ≤ C * p.ρ 0 u^(p.w-j)
  deriv : ∀ u ∈ p.strip, p.ρ 0 u < η →
    HasDerivAt (fun x => periodJet p f (u.1,x) 0) (periodJet p f u 1) u.2

theorem WeakTaylor.deriv_adjusted {p : Params} {f : Fn} {η C : ℝ} (a : WeakTaylor p f η C)
    {u : Point} (m : u ∈ p.strip) (l : p.ρ 0 u < η) :
    HasDerivAt (fun x => periodJet p f (u.1,x) 0 + circleCorrection p f 0 (u.1,x))
      (periodJet p f u 1 + circleCorrection p f 1 u) u.2 :=
  (a.deriv _ m l).add ((fourier_smooth p .one (circleAdjustment p f)).space 0 u.1 u.2)

theorem a5_weak (p : Params) (ε : ℝ) (d : 0 < ε) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {f M}, CircleL1 p ε f M →
      WeakTaylor p f η (C * charge p f M) := by
  have r : 0 < min ε 1 := lt_min d zero_lt_one
  obtain ⟨C,R,h,z,s⟩ := weak_terminal_heat p .one _ r
  let η := min R (min p.base (min ε 1 / spread p / 2))
  have w : 0 < η := lt_min z (lt_min p.base_pos (half_pos (div_pos r (spread_pos p))))
  refine ⟨C,η,h,w,?_⟩
  intro f M a
  obtain ⟨g,b,e⟩ := a.representative
  obtain ⟨_,_,k,t⟩ := s b
  have y := moment_values e b r
  have x : circleAdjustment p f = adjustment p .one g := by rw [circleAdjustment,y]; rfl
  have o : circleCorrection p f = homogeneous p .one g := by rw [circleCorrection,x]; rfl
  have q (u : Point) (m : u ∈ p.strip) (v : p.ρ 0 u < η) (j : ℕ) (l : j ≤ 1) :=
    periodJet_eq e m b.circ (b.absolute r m (v.trans_le (min_le_right _ _)) l)
  rw [charge_congr e]
  refine ⟨?_,?_,circle_mixed _ _,x.symm ▸ k,?_,?_⟩
  · intro i l
    exact (periodJet_eq e (show event p 0 ∈ p.strip from p.last) b.circ
      ((b.input' r).terminal_absolute l)).1
  · simp only [periodJet_init,zero_add]
    exact fourier_initial p .one _
  · intro u m v j l
    have g₀ := q u m v j l
    have i : p.ρ 0 u < R := v.trans_le (min_le_left _ _)
    rw [g₀.2,y,o]
    exact ⟨g₀.1,TwoOrders.radial z (fun d l => (t d l).2.1) m i l,
      TwoOrders.radial z (fun d l => (t d l).2.2) m i l⟩
  intro u m v
  have i : p.ρ 0 u < R := v.trans_le (min_le_left _ _)
  rw [(q _ m v 1 le_rfl).2]
  have e' := (t z le_rfl).1.deriv u ((Box.of_mem 0 m).inc i.le) ((Params.dx 0 m).trans_lt i)
  apply e'.congr_of_eventuallyEq
  have c : Continuous (fun x => p.ρ 0 (u.1,x)) := by unfold Params.ρ; fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds v)] with x l
  have l' : p.ρ 0 (u.1,x) < η := l
  exact (q (u.1,x) m l' 0 (by decide)).2.trans
    ((t z le_rfl).1.eq ((Box.of_mem 0 (u:=(u.1,x)) m).inc (l'.le.trans (min_le_left _ _))))

end Ricci5.Kummer.Terminal
