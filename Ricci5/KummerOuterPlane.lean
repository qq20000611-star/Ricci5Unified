import Ricci5.KummerOuterHarmonic

/-! # Actual heat evolution of an affine-frequency wave on the flat cover -/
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

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

def energy (L : E →L[ℝ] ℝ) := ∑ i : Ix, (L (e i))^2
def plane (T : ℝ) (L : E →L[ℝ] ℝ) (a : ℝ) (z : Y) :=
  Real.exp ((T-z.1)*energy L) * Real.cos (L z.2+a)

structure Wave (S : Set E) (F : Field) : Prop where
  smooth : ContDiff ℝ ∞ F
  period : ∀ v ∈ S, ∀ z, F (z.1,z.2+v) = F z
  heat : ∀ z, pd none F z = ∑ i, pd (some i) (pd (some i) F) z

@[fun_prop] theorem smooth_plane (T : ℝ) (L : E →L[ℝ] ℝ) (a : ℝ) :
    ContDiff ℝ ∞ (plane T L a) := by unfold plane; fun_prop

theorem plane_time (T : ℝ) (L : E →L[ℝ] ℝ) (a : ℝ) (z : Y) :
    pd none (plane T L a) z = -(energy L)*plane T L a z := by
  apply pd_eq (smooth_plane _ _ _)
  have g := ((((hasDerivAt_id' (0:ℝ)).const_add z.1).const_sub T).mul_const
    (energy L)).exp.mul_const (Real.cos (L z.2+a))
  simp only [plane,line,dir,Prod.smul_mk,smul_eq_mul,mul_one,smul_zero,add_zero,
    Prod.fst_add,Prod.snd_add] at *
  exact g.congr_deriv (by ring)

theorem plane_grad (T : ℝ) (L : E →L[ℝ] ℝ) (a : ℝ) (j : Ix) :
    pd (some j) (plane T L a) = fun z =>
      Real.exp ((T-z.1)*energy L) * (-Real.sin (L z.2+a) * L (e j)) := by
  funext z
  apply pd_eq (smooth_plane _ _ _)
  have g := ((((hasDerivAt_id' (0:ℝ)).mul_const (L (e j))).const_add (L z.2)).add_const a).cos.const_mul
    (Real.exp ((T-z.1)*energy L))
  simpa only [plane,space_line,map_add,map_smul,smul_eq_mul,one_mul,zero_mul,add_zero] using! g

theorem plane_second (T : ℝ) (L : E →L[ℝ] ℝ) (a : ℝ) (z : Y) (j : Ix) :
    pd (some j) (pd (some j) (plane T L a)) z = -(L (e j))^2 * plane T L a z := by
  apply pd_eq (smooth_pd (smooth_plane _ _ _) _)
  rw [plane_grad]
  have g := ((((((hasDerivAt_id' (0:ℝ)).mul_const (L (e j))).const_add
    (L z.2)).add_const a).sin.neg).mul_const (L (e j))).const_mul (Real.exp ((T-z.1)*energy L))
  simp only [plane,space_line,map_add,map_smul,smul_eq_mul,one_mul,zero_mul,add_zero] at *
  exact g.congr_deriv (by ring)

theorem Frequency.plane (h : Frequency S L) (T a : ℝ) : Wave S (Outer.plane T L a) := by
  refine ⟨smooth_plane _ _ _,?_,?_⟩
  · intro v k z
    obtain ⟨n,d⟩ := h _ k
    simp only [Outer.plane,map_add,d,add_right_comm (L z.2),Real.cos_add_int_mul_two_pi]
  intro z
  simp only [plane_time,plane_second,energy,← Finset.sum_mul,Finset.sum_neg_distrib]

end Ricci5.Outer
