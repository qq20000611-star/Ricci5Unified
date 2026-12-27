import Ricci5.KummerOuterUniqueness
import Ricci5.KummerA6Ramps

/-! # Time-localized controls with zero initial data and the exact terminal wave -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a r k : ℝ} {P Q : ℝ → ℝ} {B : Cover} {j : Ix}

open A6.Time
variable {l : ℝ} {S : Set E}

def Forced (F G : Field) (z : Y) :=
  ∃ u : Ix → ℝ, (∀ i, Curves (fun t => F (z.1,z.2+t • e i)) (u i)) ∧
    HasDerivAt (fun s => F (s,z.2)) ((∑ i, u i) + G z) z.1

theorem Forced.sub (p : Forced F H z) (q : Forced G H z) : Heated (F-G) z := by
  obtain ⟨a,j,h⟩ := p
  obtain ⟨b,k,e⟩ := q
  refine ⟨fun i => a i - b i,fun i => (j i).sub (k i),?_⟩
  rw [Finset.sum_sub_distrib]
  exact (h.sub e).congr_deriv (add_sub_add_right_eq_sub _ _ _)

def ramped (l r : ℝ) (G : Field) (z : Y) := rise l r z.1 * G z
def pulse (l r : ℝ) (G : Field) (z : Y) := deriv (rise l r) z.1 * G z

theorem Wave.pulse (p : Wave S G) (l r : ℝ) (z : Y) :
    Forced (ramped l r G) (Outer.pulse l r G) z := by
  obtain ⟨u,a,d⟩ := p.heated z
  refine ⟨fun i => rise l r z.1 * u i,fun i => (a i).mul (rise l r z.1),?_⟩
  have h := ((A6.Time.smooth l r).differentiable (by simp) z.1).hasDerivAt
  refine (h.mul d).congr_deriv ?_
  rw [← Finset.mul_sum,Outer.pulse]
  ring

@[fun_prop] theorem ramped_smooth (p : ContDiff ℝ ∞ G) (l r : ℝ) : ContDiff ℝ ∞ (ramped l r G) :=
  ((smooth _ _).comp contDiff_fst).mul p

@[fun_prop] theorem pulse_smooth (p : ContDiff ℝ ∞ G) (l r : ℝ) : ContDiff ℝ ∞ (pulse l r G) :=
  (((show ContDiff ℝ ((∞ : WithTop ENat)+1) (rise l r) by simpa using smooth l r).deriv').comp contDiff_fst).mul p

theorem pulse_stop (h : Ramp 0 T l r) (d : r < t) (x : E) (G : Field) :
    pulse l r G (t,x) = 0 := by
  rw [pulse,h.support (show t ∉ Icc l r from fun e => not_lt.mpr e.2 d),zero_mul]

end Ricci5.Outer
