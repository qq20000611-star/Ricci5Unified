import Ricci5.KummerA5Slices

/-! # Joint L¹ convergence for the genuine space-time Gaussian integral -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def joint (p : Params) (f : Fn) (u : Point) (j : ℕ) : Fn :=
  fun v => integrand p f u j v.1 v.2

theorem measurable_gaussian (a : ℝ) (j : ℕ) :
    Measurable (fun v : Point => iteratedDeriv j (gaussian a v.1) v.2) := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero,gaussian]
    fun_prop
  | succ j ih =>
    let g := fun v : Point => iteratedDeriv j (gaussian a v.1) v.2
    let D := fun (t : ℝ) (v : Point) => t⁻¹ • (g (v.1,v.2+t) - g v)
    apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) (f:=D)
    · intro t
      exact (measurable_const (a:=t⁻¹)).smul ((ih.comp
        (measurable_fst.prodMk (measurable_snd.add_const t))).sub ih)
    rw [tendsto_pi_nhds]
    intro v
    have h : ContDiff ℝ (↑(j+1 : ℕ)) (gaussian a v.1) := by unfold gaussian; fun_prop
    rw [iteratedDeriv_succ]
    exact (h.differentiable_iteratedDeriv j (Nat.cast_lt.mpr j.lt_succ_self) v.2).hasDerivAt.tendsto_slope_zero

variable {p : Params} {f : Fn} {u : Point} {j : ℕ}
namespace AbsoluteJet
variable (a : AbsoluteJet p f u j)
include a

theorem measurable_joint :
    AEStronglyMeasurable (joint p f u j)
      (((volume : Measure ℝ).restrict (past p u)).prod (volume : Measure ℝ)) := by
  have m : Continuous (fun v : Point => up p (u.1-v.1,u.2-v.2)) := by
    unfold up Params.clock; fun_prop
  have t := (measurable_gaussian p.a j).mul ((a.temp.meas.comp m.measurable).mul_const p.a)
  apply t.aestronglyMeasurable.congr
  rw [Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with v hv
  have l : (u.1-v.1,u.2-v.2) ∈ p.strip :=
    ⟨by change p.t₀ ≤ u.1-v.1; linarith [hv.1.2],(sub_le_self _ hv.1.1.le).trans a.mem.2⟩
  simp only [Pi.mul_apply,Function.comp_apply,lifted_up f l,div_mul_cancel₀ _ p.speed.ne',joint,integrand]

theorem integrable :
    IntegrableOn (joint p f u j) (past p u ×ˢ univ) := by
  rw [IntegrableOn,Measure.volume_eq_prod ℝ ℝ,←Measure.restrict_prod_eq_prod_univ]
  apply (integrable_prod_iff a.measurable_joint).mpr
  refine ⟨a.temp.slices a.mem j,?_⟩
  simp only [joint,Real.norm_eq_abs]
  exact a.abs_lag

theorem integral : flow p f j u = ∫ v in past p u ×ˢ univ, joint p f u j v := by
  have i := a.integrable
  rw [IntegrableOn,Measure.volume_eq_prod ℝ ℝ,←Measure.restrict_prod_eq_prod_univ] at i
  rw [Measure.volume_eq_prod ℝ ℝ,←Measure.restrict_prod_eq_prod_univ,integral_prod _ i]
  exact a.lag_integral.2
end AbsoluteJet

end Ricci5.Kummer.Terminal
