import Ricci5.KummerOuterRead

/-! # Differentiation of every packet against polynomially growing data -/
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

variable {K : Field}

theorem translated_deriv (k : Kernel K) (f : Moderate F) (i : Dir) :
    HasDerivAt (fun t => ∫ y, K (line y (dir i) t) * F y) (∫ y, pd i K y * F y) 0 := by
  obtain ⟨v₀,n,m,M,f⟩ := f
  obtain ⟨C,a₀,h⟩ := (k.pd i).zero.shifted (n+8)
  let A := fun t y => K (line y (dir i) t) * F y
  let B := fun t y => pd i K (line y (dir i) t) * F y
  have u : Integrable (A 0) := by
    simpa only [A,line_zero] using! f.integral k.zero k.smooth.continuous.measurable
  have v : Integrable (B 0) := by
    simpa only [B,line_zero] using! f.integral (k.pd i).zero (k.pd i).smooth.continuous.measurable
  have a : ∀ t, Measurable (A t) := by
    intro t
    apply Measurable.mul _ f.meas
    exact k.smooth.continuous.measurable.comp (by unfold line; fun_prop)
  have l : ∀ᵐ y, ∀ t ∈ Ioo (-1:ℝ) 1, ‖B t y‖ ≤ C * M * weight v₀ y := by
    filter_upwards [regular_ae v₀] with y q
    intro t ht
    have b : ‖t • dir i‖ ≤ 1 := by
      rw [norm_smul,norm_dir,mul_one,Real.norm_eq_abs]
      exact (abs_lt.mpr ht).le
    exact major f (zero_le_one.trans a₀) q (h y _ b)
  have x := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=A) (F':=B)
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall fun t => (a t).aestronglyMeasurable) u v.aestronglyMeasurable
    l ((weight_int v₀).const_mul (C*M)) (Eventually.of_forall fun y t _ =>
      (pd_diff k.smooth i y t).mul_const (F y))
  simpa only [A,B,line_zero] using! x.2

theorem avg_diff (k : Kernel K) (f : Order F) (b₀ : 0 < b) (i : Dir) (z : Y) :
    HasDerivAt (fun t => avg b K F (line z (dir i) t))
      ((b^cost i)⁻¹ * avg b (pd i K) F z) 0 := by
  have r := (translated_deriv k (f.sampled z b₀) i).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_mul ((b^cost i)⁻¹)) (by simp)
  simp only [mul_one,smul_eq_mul] at r
  refine r.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have j : line z (dir i) t = z + δ b (((b^cost i)⁻¹*t) • dir i) := by
    rw [δ_smul,δ_dir,smul_smul,mul_comm _ (b^cost i),mul_inv_cancel_left₀
      (pow_ne_zero (cost i) b₀.ne')]
    rfl
  dsimp only
  rw [j,avg_translate]
  rfl

end Ricci5.Outer
