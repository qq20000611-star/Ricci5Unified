import Ricci5.KummerA2Reconstruction

/-! # The first derivative jet of the heat operator on a third-order field -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def gradientP (V : Tower) (i : Ix) : Field :=
  V [some i,none] - (fun z => ∑ j, V (some i::second j) z)

variable {V : Tower} {D : Set Y} {J : Set ℝ} {a M : ℝ}

theorem Jets.derivativeP (v : Jets J V 3) (i : Ix) (t : ℝ) (s : t ∈ J) :
    Spatial i (P V) (gradientP V i) t := by
  intro x
  exact (v.space dt (by decide) i t s x).sub
    (HasDerivAt.fun_sum (A:=fun j (r : ℝ) => V (second j) (t,x+r • e i))
      (fun j _ => v.space (second j) (by simp) i t s x))

theorem operator_tick (h : Whole D V 3 a M) : Tick D (P V) (1+a) (6*M) := by
  rw [show 6*M = M + 5*M by ring]
  exact (h.time dt rfl).sub (tick_sum (G:=fun i => V (second i))
    (fun i => h.time _ (by simp)))

theorem operator_osc (h : Whole D V 3 a M) (i : Ix) : Osc D (gradientP V i) a (6*M) := by
  rw [show 6*M = M + 5*M by ring]
  exact (h.top [some i,none] rfl).sub (osc_sum (G:=fun j => V (some i::second j))
    (fun j => h.top _ (by simp [cost])))

theorem operator_grad_bound (h : Whole D V 3 a M) (i : Ix) :
    Bdd D (gradientP V i) (6*M) := by
  rw [show 6*M = M + 5*M by ring]
  exact (h.sup [some i,none] le_rfl).sub (bdd_sum (G:=fun j => V (some i::second j))
    (fun j => h.sup _ (by simp [cost])))

end Ricci5.Kummer.AxisHeat
