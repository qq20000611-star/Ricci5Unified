import Ricci5.EguchiHansonSquarePair

/-! Fatou's lemma for the cutoff energy after adding an integrable
lower bound. This avoids any prior L² assumption on the derivative. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open Ricci5.EguchiHanson.Link
variable {a : ℝ} {P H : Field}

open scoped ENNReal
open Ricci5.Kummer.Radial

theorem square_fatou {μ : Measure EulerShell} {f B : EulerShell → ℝ}
    {Q : ℕ → EulerShell → ℝ}
    (mf : AEStronglyMeasurable f μ) (b : Integrable B μ)
    (q : ∀ n, Integrable (Q n) μ) (zero : ∀ n, (∫ y, Q n y ∂μ)=0)
    (bd : ∀ n, ∀ᵐ y ∂μ, (exhaust n y*f y)^2≤Q n y+B y) : MemLp f 2 μ := by
  let D (n) (y) := Q n y+B y
  have d (n) : Integrable (D n) μ := (q n).add b
  have pos (n) : 0 ≤ᵐ[μ] D n := (bd n).mono fun y h => (sq_nonneg _).trans h
  have avg (n) : (∫⁻ y, ENNReal.ofReal (D n y) ∂μ)=ENNReal.ofReal (∫ y, B y ∂μ) := by
    rw [←ofReal_integral_eq_lintegral_ofReal (d n) (pos n)]
    unfold D
    rw [integral_add (q n) b,zero,zero_add]
  have le : (∫⁻ y, ENNReal.ofReal (‖f y‖^2) ∂μ) ≤
      ∫⁻ y, liminf (fun n => ENNReal.ofReal (D n y)) atTop ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_all_iff.mpr bd] with y h
    apply le_liminf_of_le (by isBoundedDefault)
    filter_upwards [exhaust_eventually y] with n v
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs,sq_abs,v.1,one_mul] using h n
  have fat := lintegral_liminf_le' (u:=atTop) (μ:=μ) (f:=fun n y => ENNReal.ofReal (D n y))
    (fun n => (d n).aemeasurable.ennreal_ofReal)
  apply (memLp_two_iff_integrable_sq_norm mf).mpr
  refine ⟨mf.norm.pow 2,(hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr ?_⟩
  refine lt_of_le_of_lt (le.trans fat) ?_
  simp_rw [avg]
  rw [liminf_const]
  exact ENNReal.ofReal_lt_top

theorem energy_lower (d s M : ℝ) (x y : Space4) (hs : |s|≤M) (k : Fin 4) :
    (d*x k)^2≤4*d^2*(x ⬝ᵥ x)+8*d*s*(y ⬝ᵥ x)+8*M^2*(y ⬝ᵥ y) := by
  have b (i : Fin 4) :
      (d*x i)^2 ≤ 4*d^2*(x i*x i)+8*d*s*(y i*x i)+8*M^2*(y i*y i) := by
    have h : s^2≤M^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (y i)),
      sq_nonneg (d*x i),sq_nonneg (d*x i+2*s*y i)]
  refine (Finset.single_le_sum (f:=fun i => (d*x i)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ k)).trans ?_
  simp only [dotProduct,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => b i

end Ricci5.EguchiHanson.AngularForms.FrameJet
