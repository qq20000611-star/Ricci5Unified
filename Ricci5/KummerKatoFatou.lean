import Ricci5.KummerKatoGap
import Ricci5.EguchiHansonMetricShells

/-! # A cutoff inequality yielding integrability as well as a bound on the full integral -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm EguchiHanson.Link
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {g : ℕ → X → ℝ}

theorem test_bound (m : AEStronglyMeasurable f μ) (b : 0 ≤ᵐ[μ] f)
    (i : ∀ n, Integrable (g n) μ) (p : ∀ n, 0 ≤ᵐ[μ] g n)
    (e : ∀ᵐ y ∂μ, ∀ᶠ n in atTop, f y ≤ g n y)
    (c : 0 ≤ C) (h : ∀ᶠ n in atTop, (∫ y, g n y ∂μ) ≤ C) :
    Integrable f μ ∧ (∫ y, f y ∂μ) ≤ C := by
  have l : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≤ ENNReal.ofReal C := by
    have j : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≤
        ∫⁻ y, liminf (fun n => ENNReal.ofReal (g n y)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [e] with y k
      exact le_liminf_of_le (by isBoundedDefault) (k.mono fun _ v => ENNReal.ofReal_le_ofReal v)
    refine j.trans ((lintegral_liminf_le' (u:=atTop) (μ:=μ)
      (f:=fun n y => ENNReal.ofReal (g n y)) (fun n => (i n).aemeasurable.ennreal_ofReal)).trans ?_)
    apply liminf_le_of_le (by isBoundedDefault)
    intro z u
    obtain ⟨n,d,k⟩ := (u.and h).exists
    apply d.trans
    rw [← ofReal_integral_eq_lintegral_ofReal (i n) (p n)]
    exact ENNReal.ofReal_le_ofReal k
  have d : Integrable f μ :=
    ⟨m,(hasFiniteIntegral_iff_ofReal b).mpr (l.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨d,(ENNReal.ofReal_le_ofReal_iff c).mp
    ((ofReal_integral_eq_lintegral_ofReal d b).trans_le l)⟩

end Ricci5.Kato
