import Ricci5.KummerMainReadings

/-! # An explicit finite heat polynomial for the leading odd drift -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Drift
variable {p : Params} {b : Pattern} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi}
  {c q r t M N : ℝ} {U V : Jet} {u v : Point}

def previous (p : Params) := p.n-1
theorem previous_add (p : Params) : previous p + 1 = p.n := by
  have := p.n_ge
  unfold previous
  omega

theorem previous_le (p : Params) : previous p ≤ p.k := by unfold previous Params.k; omega
theorem previous_large (p : Params) : 3 ≤ previous p := by
  unfold previous; have := p.n_ge; omega

def basis (p : Params) (b : Pattern) : Coeff p := (terminal_mem b (previous_le p)).choose
def profile (p : Params) (b : Pattern) := fourier p b (basis p b)

theorem profile_smooth (p : Params) (b : Pattern) : SmoothHeat p (profile p b) :=
  fourier_smooth _ _ _

theorem diagonal (p : Params) (e : b.atEvent c) (i : ℕ) (h : i ≤ previous p) :
    profile p b i (event p c) =
      if i = previous p then (previous p).factorial * b.lead c (previous p) else 0 := by
  have x : (fun x => profile p b 0 (p.T,x)) = b.terminal (previous p) :=
    (fourier_final _ _ _).trans (terminal_mem b (previous_le p)).choose_spec
  rw [event,(profile_smooth p b).trace,x,Pattern.diagonal e _ _ h]

theorem vanish (p : Params) (e : b.atEvent c) :
    Vanish p c (profile p b) (previous p) := by
  intro i h
  rw [diagonal p e i h.le,ite_eq_right h.ne]

theorem profile_regular (p : Params) (b : Pattern) :
    Regular p b (bundle p (profile p b)) (previous p) :=
  ⟨fourier_forward _ _ _,fourier_sym _ _ _,fourier_global _ _ _,
    collect_both fun _ a => (profile_smooth p b).local_order (vanish p a) (previous_large p)⟩

def shifted (V : Chain) : Chain := fun j => V (j+1)
theorem derivative {V : Chain} (h : SmoothHeat p V) : SmoothHeat p (shifted V) :=
  ⟨⟨fun j => h.space (j+1),fun j => h.time (j+1)⟩,fun j => h.continuous (j+1)⟩

def coefficient (p : Params) (c : ℝ) := (p.n:ℝ)*(-Real.sin c)

/-- The signs are taken at the actual event, so after multiplication by
the odd drift the two leading coefficients agree. -/
theorem leading (p : Params) (e : (Pattern.pair z hz).atEvent c) :
    Vanish p c (shifted (seedHeat p (.pair z hz) 0) -
      coefficient p c • profile p (.pair z hz)) p.n := by
  intro i h
  have k : i ≤ previous p := by unfold previous; omega
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,shifted,
    seed_diagonal p e 0 _ (by rw [Params.d_zero]; omega : i+1 ≤ p.d 0),
    diagonal p e _ k]
  by_cases t : i = previous p
  · subst i
    rw [ite_eq_left (show previous p+1=p.d 0 from previous_add p),ite_eq_left rfl,
      Params.d_zero,coefficient,←previous_add p]
    simp only [Nat.factorial_succ,Nat.cast_mul,Pattern.lead,pow_succ]
    ring
  rw [ite_eq_right (by rw [Params.d_zero]; have := previous_add p; omega : i+1 ≠ p.d 0),ite_eq_right t,mul_zero,sub_zero]

theorem higher (p : Params) (e : b.atEvent c) :
    Vanish p c (shifted (seedHeat p b 1)) p.n := by
  intro i h
  have k : i+1 < p.d 1 := by rw [Params.d_one,Params.k]; omega
  rw [shifted,seed_diagonal p e 1 _ k.le,ite_eq_right k.ne]

theorem same {B : Fn} (e : (Pattern.pair z hz).atEvent c) (o : oddOn p B) :
    B (p.T,c)*coefficient p c = B (p.T,z)*coefficient p z := by
  change c = z ∨ c = -z at e
  rcases e with rfl | rfl
  · rfl
  change B (flip (p.T,z))*_ = _
  rw [o _ p.last,coefficient,coefficient,Real.sin_neg]
  ring

end Drift

end Ricci5.Kummer.Main
