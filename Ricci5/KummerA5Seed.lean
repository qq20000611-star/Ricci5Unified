import Ricci5.KummerA5Coefficients
import Ricci5.KummerA5Vanish

/-! # The actual pair of finite Fourier heat solutions and the leading coefficients -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def Params.d (p : Params) (i : Fin 2) := p.n + i.val
@[simp] theorem Params.d_zero (p : Params) : p.d 0 = p.n := rfl
@[simp] theorem Params.d_one (p : Params) : p.d 1 = p.k := rfl
theorem Params.d_le (p : Params) (i : Fin 2) : p.d i ≤ p.k := by unfold d k; omega
theorem Params.le_d (p : Params) (i : Fin 2) : p.n ≤ p.d i := Nat.le_add_right _ _

def seedCoeffs (p : Params) (b : Pattern) (i : Fin 2) : Coeff p :=
  (terminal_mem b (p.d_le i)).choose

theorem synth_seed (p : Params) (b : Pattern) (i : Fin 2) :
    synth p b (seedCoeffs p b i) = b.terminal (p.d i) :=
  (terminal_mem b (p.d_le i)).choose_spec

def seedHeat (p : Params) (b : Pattern) (i : Fin 2) :=
  fourier p b (seedCoeffs p b i)
def seed (p : Params) (b : Pattern) (amp : ℝ) (i : Fin 2) : Jet :=
  amp • bundle p (seedHeat p b i)

theorem seed_smooth (p : Params) (b : Pattern) (i : Fin 2) :
    SmoothHeat p (seedHeat p b i) := fourier_smooth _ _ _

theorem seed_final (p : Params) (b : Pattern) (i : Fin 2) :
    (fun x => seedHeat p b i 0 (p.T,x)) = b.terminal (p.d i) :=
  (fourier_final _ _ _).trans (synth_seed _ _ _)

theorem seed_trace (p : Params) (b : Pattern) (amp : ℝ) (i : Fin 2) (x : ℝ) :
    seed p b amp i .v (p.T,x) = amp * b.terminal (p.d i) x :=
  congrArg (amp * ·) (congrFun (seed_final p b i) x)

theorem seed_one (p : Params) (x : ℝ) :
    seed p .one 1 0 .v (p.T,x) = (1-Real.cos x)^p.m ∧
    seed p .one 1 1 .v (p.T,x) = Real.sin x * (1-Real.cos x)^p.m := by
  rw [seed_trace,seed_trace,Params.d_zero,Params.d_one,Params.k,Params.n,
    Pattern.terminal_even,Pattern.terminal_odd,one_mul,one_mul,mul_comm (Real.sin x)]
  exact ⟨rfl,rfl⟩

theorem seed_pair (p : Params) (z : ℝ) (hz : z ∈ Ioo 0 Real.pi) (amp x : ℝ) (i : Fin 2) :
    seed p (.pair z hz) amp i .v (p.T,x) = amp * (Real.cos x-Real.cos z)^(p.d i) :=
  seed_trace _ _ _ _ _

theorem seed_heat (p : Params) (b : Pattern) (amp : ℝ) (i : Fin 2) :
    heat p (seed p b amp i) = 0 := by rw [seed,heat_smul,heat_bundle,smul_zero]

theorem seed_initial (p : Params) (b : Pattern) (amp : ℝ) (i : Fin 2) :
    Initial p b (seed p b amp i) := (fourier_initial p b _).smul amp

variable {b : Pattern} {c : ℝ}

theorem seed_diagonal (p : Params) (a : b.atEvent c) (i : Fin 2) (j : ℕ) (l : j ≤ p.d i) :
    seedHeat p b i j (event p c) =
      if j = p.d i then (p.d i).factorial * b.lead c (p.d i) else 0 := by
  rw [event,(seed_smooth p b i).trace,seed_final,Pattern.diagonal a _ _ l]

theorem seed_vanish (p : Params) (a : b.atEvent c) (i : Fin 2) :
    Vanish p c (seedHeat p b i) p.n := by
  intro j h
  have l := h.trans_le (p.le_d i)
  rw [seed_diagonal _ a _ _ l.le,ite_eq_right l.ne]

theorem seed_unique (p : Params) (b : Pattern) (amp : ℝ) (i : Fin 2) (v : Coeff p)
    (h : ∀ x, fourier p b v 0 (p.T,x) = amp * b.terminal (p.d i) x) :
    v = amp • seedCoeffs p b i := by
  apply synth_injective p b
  rw [map_smul,synth_seed,←fourier_final]; exact funext h

end Ricci5.Kummer.Terminal
