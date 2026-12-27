import Ricci5.KummerA5TestIntegral

/-! # Verification of a nonzero adjustment, the sign of the solution and positivity of the norm -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace PowerTest
variable {p : Params} {b : Pattern} {u : Point} {c : ℝ}

def constant (p : Params) (r : ℝ) : Coeff p := Pi.single 0 r

theorem constant_jet (p : Params) (b : Pattern) (r : ℝ) (j : ℕ) (u : Point) :
    fourier p b (constant p r) j u = if j = 0 then r else 0 := by
  rw [fourier,combine_apply,Finset.sum_eq_single 0]
  · cases b <;> cases j <;> simp [constant,tones,tone,Pattern.phase,Pattern.freq,multiplier]
  · intro i _ l; rw [constant,Pi.single_eq_of_ne l,zero_mul]
  simp

theorem coeff_eval (p : Params) (b : Pattern) (j : ℕ) (c : ℝ) :
    coeff p c (force p b).src j = if j = 0 then primitive p p.t₀ else 0 := by
  cases j with
  | zero =>
    rw [coeff,duhamel_value b (show event p c ∈ p.strip from p.last)]
    simp [event,primitive]
  | succ j =>
    simp only [coeff,flow,event,high_wave b (AxisHeat.scale_pos p.base_pos _),tsum_zero,
      Nat.succ_ne_zero,↓reduceIte]

theorem terminal (p : Params) (b : Pattern) :
    terminalMap p b (force p b) = constant p (-primitive p p.t₀) := by
  symm
  apply (terminal_unique b.atCenter (force p b) _).mp
  intro j _
  rw [constant_jet,coeff_eval]
  split <;> simp

theorem initial (p : Params) (b : Pattern) :
    initialMap p b (force p b) = constant p (-primitive p p.t₀) := by
  ext i
  change adjustment p b (force p b).src i * multiplier p (b.freq i) p.t₀ = _
  rw [←terminalMap_apply,terminal]
  by_cases h : i = 0
  · subst i; cases b <;> simp [multiplier,Pattern.freq]
  rw [constant,Pi.single_eq_of_ne h,zero_mul]

theorem explicit (b : Pattern) (m : u ∈ p.strip) :
    (J p b (force p b)).raw .v u = -((p.T-u.1)^(p.m+2) / ((p.m:ℝ)+2)) := by
  rw [J_gaussian _ m,←((force p b).global.integral (norm_nonneg _) m).2,
    duhamel_value b m,terminal,constant_jet,ite_eq_left rfl,primitive,primitive]
  ring
end PowerTest

theorem J_injective (p : Params) (b : Pattern) : Function.Injective (J p b) := by
  intro f g h
  apply Y.ext
  intro u s
  rw [←(J_solves f).pde s,h,(J_solves g).pde s]

theorem J_norm_pos (p : Params) (b : Pattern) : 0 < ‖J p b‖ := by
  apply norm_pos_iff.mpr
  intro h
  have e := PowerTest.explicit b (show (p.t₀,0) ∈ p.strip from p.first)
  rw [h] at e
  exact (neg_ne_zero.mpr (PowerTest.primitive_pos p).ne') e.symm

end Ricci5.Kummer.Terminal
