import Ricci5.KummerA5PeriodicKernel
import Ricci5.KummerA5Coefficients

/-! # All mixed heat-polynomial moments and their simultaneous cancellation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def mixedAt (p : Params) (c : ℝ) (j l : ℕ) (g : Fn) :=
  iteratedDeriv l (fun t => iteratedDeriv j (fun x => g (t,x)) c) p.T

def MixedZero (p : Params) (c : ℝ) (g h : Fn) :=
  ∀ j l, j + 2*l ≤ p.k → mixedAt p c j l g + mixedAt p c j l h = 0

variable {p : Params} {b : Pattern} {c : ℝ} {f : Fn} {V : Chain}

theorem Caloric.mixedAt_eq (a : Caloric p V) (c : ℝ) (j l : ℕ) :
    mixedAt p c j l (V 0) = p.a^l * V (j+2*l) (event p c) := by
  rw [mixedAt,a.mixed]; rfl

theorem mixedZero_iff (a : Caloric p V) :
    MixedZero p c (expansion p c (moments p c f) 0) (V 0) ↔ Cancels p c f V := by
  have d := (expansion_smooth p c (moments p c f)).toCaloric
  constructor
  · intro e j l
    have z := e j 0 (by simpa using l)
    simp only [d.mixedAt_eq,a.mixedAt_eq,mul_zero,add_zero,pow_zero,one_mul] at z
    have x := expansion_event p c (moments p c f) ⟨j,by omega⟩
    exact (congrArg (· + V j (event p c)) x.symm).trans z
  intro e j l h
  rw [d.mixedAt_eq,a.mixedAt_eq,←mul_add]
  have x := expansion_event p c (moments p c f) ⟨j+2*l,by omega⟩
  exact mul_eq_zero_of_right _ ((congrArg (· + V (j+2*l) (event p c)) x).trans (e _ h))

theorem J_mixed (a : b.atEvent c) (v : Y p b) :
    MixedZero p c (expansion p c (momentMap p b c v) 0)
      (fourier p b (terminalMap p b v) 0) := by
  rw [momentMap_apply a,terminalMap_apply,mixedZero_iff (fourier_smooth _ _ _).toCaloric]
  exact v.datum.cancels a

theorem J_moment (a : b.atEvent c) (v : Y p b) (i : Fin (p.k+1)) :
    IntegrableOn (periodSource p v.src (event p c) i) (turn (Ico p.t₀ p.T)) ∧
      momentMap p b c v i = ∫ s in Ico p.t₀ p.T, ∫ x in Ico (-Real.pi) Real.pi,
        iteratedDeriv i (periodicKernel p (p.T-s)) (c-x) * v.src (s,x) := by
  obtain ⟨M,_,h⟩ := v.datum.strong a
  have m := h.terminal_absolute (show i.val ≤ p.k by omega)
  rw [momentMap_apply a]
  exact ⟨(m.period_integral v.circ).1,m.iterated v.circ⟩

theorem J_gaussian (v : Y p b) {u : Point} (s : u ∈ p.strip) :
    (J p b v).raw .v u = integralHeat p v.src u + fourier p b (terminalMap p b v) 0 u := by
  rw [←J_read v .v s,terminalMap_apply,←(v.global.integral (norm_nonneg _) s).2]
  rfl

theorem J_periodic_integral (v : Y p b) {u : Point} (s : u ∈ p.strip) :
    (J p b v).raw .v u =
      (∫ t in Ico p.t₀ u.1, ∫ x in Ico (-Real.pi) Real.pi,
        periodicKernel p (u.1-t) (u.2-x) * v.src (t,x)) +
        fourier p b (terminalMap p b v) 0 u := by
  have i := (v.global.absolute_jet (norm_nonneg _) s (j:=0) (by decide)).iterated v.circ
  simp only [iteratedDeriv_zero] at i
  rw [J_gaussian v s,←(v.global.integral (norm_nonneg _) s).2,i]

end Ricci5.Kummer.Terminal
