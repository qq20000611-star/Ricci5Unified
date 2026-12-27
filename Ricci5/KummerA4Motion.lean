import Ricci5.KummerA4Cutoff

/-! # The localized change of variables on the lift and its space-time derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

theorem per_deriv (h : Function.Periodic χ (2*Real.pi)) :
    Function.Periodic (deriv χ) (2*Real.pi) := by
  intro x
  rw [←deriv_comp_add_const,show (fun y => χ (y+2*Real.pi)) = χ from funext h]

theorem Cutoff.even_deriv (a : Cutoff z r χ) (x : ℝ) : deriv χ (-x) = deriv χ x := by
  have e := deriv_comp_neg χ x
  rw [show (fun y => χ (-y)) = -χ from funext a.odd,deriv.neg] at e
  exact neg_injective e.symm

theorem Cutoff.odd_second (a : Cutoff z r χ) (x : ℝ) :
    deriv (deriv χ) (-x) = -deriv (deriv χ) x := by
  have e := deriv_comp_neg (deriv χ) x
  rw [show (fun y => deriv χ (-y)) = deriv χ from funext a.even_deriv] at e
  linarith

theorem per_bound (i : Function.Periodic χ (2*Real.pi)) (w : Continuous χ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, |χ x| ≤ M := by
  obtain ⟨m,g⟩ := (show IsCompact Mirror.arc from isCompact_Icc).exists_bound_of_continuousOn
    w.continuousOn
  refine ⟨max 1 m,zero_lt_one.trans_le (le_max_left _ _),fun x => ?_⟩
  obtain ⟨y,j,l,rfl⟩ := circle_repr x
  rw [i.zsmul l y,←Real.norm_eq_abs]
  exact (g y j).trans (le_max_right _ _)

structure Motion where
  z : ℝ
  b : ℝ → ℝ
  χ : ℝ → ℝ

namespace Motion

variable (φ : Motion)

def pos : Fn := fun u => u.2 + φ.χ u.2 * (φ.b u.1-φ.z)
def map (u : Point) := (u.1,φ.pos u)
def D : Fn := fun u => 1 + deriv φ.χ u.2 * (φ.b u.1-φ.z)
def DD : Fn := fun u => deriv (deriv φ.χ) u.2 * (φ.b u.1-φ.z)
def velocity (B : Fn) : Fn := fun u => φ.χ u.2 * (-B (u.1,φ.b u.1))

theorem spatial (f : Cutoff φ.z r φ.χ) (t x : ℝ) :
    HasDerivAt (fun y => φ.pos (t,y)) (φ.D (t,x)) x :=
  (hasDerivAt_id' x).add (((f.smooth.differentiable (by simp)) x).hasDerivAt.mul_const (φ.b t-φ.z))

theorem second (f : Cutoff φ.z r φ.χ) (t x : ℝ) :
    HasDerivAt (fun y => φ.D (t,y)) (φ.DD (t,x)) x :=
  (((((contDiff_infty_iff_deriv.mp f.smooth).2.differentiable (by simp)) x).hasDerivAt).mul_const
    (φ.b t-φ.z)).const_add 1

theorem temporal (a : Path p B φ.z φ.b) : Temporal p φ.pos (φ.velocity B) := by
  intro x t i
  exact (((a.deriv t i).sub_const φ.z).const_mul (φ.χ x)).const_add x

theorem translated (a : φ.χ =ᶠ[𝓝 u.2] fun _ => s) :
    φ.pos u = u.2+s*(φ.b u.1-φ.z) ∧ φ.D u = 1 ∧ φ.DD u = 0 ∧
      φ.velocity B u = s*(-B (u.1,φ.b u.1)) := by
  simp only [pos,D,DD,velocity,a.eq_of_nhds,a.deriv_eq,a.deriv.deriv_eq,
    deriv_const',zero_mul,add_zero,and_self]

end Motion

end Anchor

end Ricci5.Kummer.Terminal
