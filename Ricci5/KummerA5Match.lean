import Ricci5.KummerA5Series
import Ricci5.KummerA5Interpolation
import Ricci5.KummerA5Convolution

/-! # Bounded interpolation and the two realizations of the terminal moments -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def moments (p : Params) (c : ℝ) (f : Fn) : Coeff p := fun i => coeff p c f i
def expansion (p : Params) (c : ℝ) (v : Coeff p) : Chain := combine (Qchain p c) v
def adjustment (p : Params) (b : Pattern) (f : Fn) : Coeff p :=
  solveTable p b (-moments p b.center f)
def homogeneous (p : Params) (b : Pattern) (f : Fn) :=
  fourier p b (adjustment p b f)
def adjusted (p : Params) (b : Pattern) (f : Fn) := tuned p f (homogeneous p b f)

theorem expansion_value (p : Params) (c : ℝ) (v : Coeff p) (u : Point) :
    expansion p c v 0 u = ∑ i, v i * Q p.a i (u.2-c) (u.1-p.T) := by
  simp only [expansion,combine_apply,Qchain_base]

theorem expansion_smooth (p : Params) (c : ℝ) (v : Coeff p) :
    SmoothHeat p (expansion p c v) := SmoothHeat.sum (Qchain_smooth _ _) _

theorem expansion_event (p : Params) (c : ℝ) (v : Coeff p) (i : Fin (p.k+1)) :
    expansion p c v i (event p c) = v i := by
  simp [expansion,combine_apply,Qchain_event]

theorem expansion_cancel (p : Params) (c : ℝ) (f : Fn) :
    Cancels p c f (expansion p c (-moments p c f)) := by
  intro j l
  have h := expansion_event p c (-moments p c f) ⟨j,by omega⟩
  exact add_eq_zero_iff_eq_neg'.mpr h

theorem homogeneous_cancel (p : Params) (b : Pattern) (f : Fn) :
    Cancels p b.center f (homogeneous p b f) := by
  intro j l
  have h := congrFun (solveTable_apply p b (-moments p b.center f)) ⟨j,by omega⟩
  exact add_eq_zero_iff_eq_neg'.mpr h

variable {p : Params} {c ε M N : ℝ} {f : Fn}

theorem Input₁.mono (h : Input₁ p c ε f M) (d : M ≤ N) : Input₁ p c ε f N :=
  ⟨h.temp,h.radius,h.nn.trans d,h.mass.trans d,fun u hu v l =>
    (h.bound hu v l).trans (mul_le_mul_of_nonneg_right d
      (Real.rpow_nonneg (p.ρ_nn c u) _))⟩

theorem moment_cost (p : Params) (c ε : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {f M}, Input₁ p c ε f M → ‖moments p c f‖ ≤ A*M := by
  obtain ⟨A,d,g⟩ := collect_cost (fun i : Fin (p.k+1) =>
    expense p c ε * (AxisHeat.geom (exponent p i) * p.base^exponent p i))
  refine ⟨A,d,fun {_ _} h => (pi_norm_le_iff_of_nonneg (mul_nonneg d.le h.nn)).mpr ?_⟩
  intro i
  rw [Real.norm_eq_abs]
  apply (h.terminal_sum (j:=i.val) (by omega)).2.trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (g i) h.nn

theorem adjustment_cost (p : Params) (b : Pattern) (ε : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {f M}, Input₁ p b.center ε f M → ‖adjustment p b f‖ ≤ A*M := by
  obtain ⟨A,d,g⟩ := moment_cost p b.center ε
  let L := (solveTable p b).toContinuousLinearMap
  refine ⟨(‖L‖+1)*A,by positivity,?_⟩
  intro f M h
  apply (L.le_opNorm (-moments p b.center f)).trans
  rw [norm_neg,mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (g h) (norm_nonneg _) (by positivity)

end Ricci5.Kummer.Terminal
