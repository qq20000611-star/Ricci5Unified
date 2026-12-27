import Ricci5.EguchiHansonEnergyIntegrability
import Ricci5.EguchiHansonRawTraces

/-! A pointwise Lichnerowicz kernel component is coclosed under
trace, flux integrability and radial symbol hypotheses. All estimates
are restricted to the actual open Euler chart. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open scoped Quaternion RealInnerProductSpace
open Ricci5.Kummer.Radial
variable {a : ℝ} {H : Field}

theorem ae_box (ha : 0<a) : ∀ᵐ y ∂metricEndVolume a a, y∈regularBox a := by
  rw [box_eq ha]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (open_box a).measurableSet)

structure KernelComponent (a : ℝ) (H : Field) : Prop where
  smooth : ∀ y∈regularBox a, C2 H (coords y)
  left : ∀ y∈regularBox a, ∀ᶠ z in 𝓝 (coords y), LeftForm (H z)
  kernel : ∀ y∈regularBox a, tensorLichnerowicz a H (coords y)=0
  traces : ∀ n, BoxTrace a (boxFlux a (testFlux a H n))
  gradient : ∀ n k, IntegrableOn (boxGrad a (testFlux a H n) k) (regularBox a)
  decay : ∃ C : ℝ, 0≤C ∧ ∀ y∈regularBox a, 1≤y.1 → ‖radialTerm a H y‖≤C/y.1^2

theorem KernelComponent.div_zero (h : KernelComponent a H) (ha : 0<a) :
    ∀ y∈regularBox a, delta a H (coords y)=0 := by
  classical
  obtain ⟨C,hc,bd⟩ := h.decay
  let U := (regularBox a).indicator (radialTerm a H)
  have u : U=ᵐ[metricEndVolume a a]radialTerm a H :=
    (ae_box ha).mono fun _ m => Set.indicator_of_mem m _
  have b (y : EulerShell) (m : 1≤y.1) : ‖U y‖≤C/y.1^2 := by
    by_cases e : y∈regularBox a
    · rw [show U y=radialTerm a H y from Set.indicator_of_mem e _]
      exact bd _ e m
    · rw [show U y=0 from Set.indicator_of_notMem e _,norm_zero]
      positivity
  have ms := (symbol_measurable ha h.smooth).congr u.symm
  have mw := divergence_measurable ha h.smooth
  have ce (n) : Integrable (fun y => ‖cutError U n y‖^2) (metricEndVolume a a) := by
    rw [endVolume_eq ha le_rfl] at ms ⊢
    exact (cutError_limit ha hc ms b).1 n
  have same (n) : (fun y => ⟪divergenceForm a H y,squaredTest (divergenceForm a H) U n y⟫)
      =ᵐ[metricEndVolume a a] (fun y => ⟪divergenceForm a H y,
        squaredTest (divergenceForm a H) (radialTerm a H) n y⟫) := by
    filter_upwards [u] with y e
    simp only [squaredTest,e]
  have test : StationaryTest a (divergenceForm a H) U := by
    refine ⟨mw,ms,?_,?_⟩
    · intro n
      have i := pair_integrable ha h.smooth h.left h.kernel n (h.gradient n)
      exact energy_integrable mw (i.congr (same n).symm) (ce n)
    · intro n
      exact (integral_congr_ae (same n)).trans
        (stationary_pair ha h.smooth h.left h.kernel n (h.traces n) (h.gradient n))
  have z := test.vanish ha hc b
  have e : (fun y => delta a H (coords y))=ᵐ[volume.restrict (regularBox a)] fun _ => 0 :=
    ae_regularBox ha le_rfl (z.mono fun _ hy => asQ_zero hy)
  have d : ContinuousOn (fun y => delta a H (coords y)) (regularBox a) := by
    intro y m
    exact ((differentiableAt_pi.mpr (delta_diff ha (coords_chart m) (h.smooth y m))).continuousAt.comp
      coords_cont.continuousAt).continuousWithinAt
  exact fun y m => Measure.eqOn_open_of_ae_eq e (open_box a) d continuousOn_const m

end Ricci5.EguchiHanson.AngularForms.FrameJet
