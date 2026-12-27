import Ricci5.KummerMovingUniform
import Ricci5.KummerWindowUniform
import Ricci5.KummerSourceInterpolation
import Ricci5.KummerSourceAlgebra
import Ricci5.KummerHolderCubes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smoothing converges on all source tests of a fixed background
at any smaller positive Hölder exponent. The uniform value estimate
uses a common index for every admissible centre, radius and component. -/
noncomputable section
open Filter Metric
namespace Ricci5.Kummer.RealGeometry.Localize.Smoothing
open CanonicalForm CapMetric FibreWeight Schauder
open Concentration Concentration.Physical

variable {u : OneForm} {ν α β : ℝ} (D : Smoothing u β)

theorem source_values_uniform (P : BackgroundScale) (ν : ℝ)
    (ha : 0 < β) (hb : β < 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c h, h ≤ 1 → Admissible P h c → ∀ j, ∀ x ∈ closedBall (0:E) h,
      |sourceValues P ν (D.form n - u) c j x| ≤ ε := by
  have core := eventually_all.mpr fun b => eventually_all.mpr fun s => eventually_all.mpr
    fun j => core_family_uniform P ν D ha hb b s j he
  have shell := eventually_all.mpr fun b => eventually_all.mpr fun s => eventually_all.mpr
    fun j => shell_family_uniform P ν D ha hb b s j he
  have win := eventually_all.mpr fun j => window_family_uniform P ν D ha hb j he
  filter_upwards [core,shell,win] with n hc hs hw c h h1 ok j x hx
  rw [sourceValues,physical_values_sub,Pi.sub_apply]
  cases c with
  | core b s p => exact hc b s j p h h1 ok x hx
  | shell b s r z => exact hs b s j r z h h1 ok x hx
  | window t => exact hw j t h h1 ok x hx

theorem charts_uniform (P : BackgroundScale) (lo : 0 < ν)
    (ha : 0 < α) (hab : α < β) (hb : β < 1) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, SourceCharts P ν α (D.form n - u) ε := by
  have hβ := ha.trans hab
  obtain ⟨B,hB,bound⟩ := holder_charts_bounded P ν D lo hβ hb
  have lim : SourceCharts P ν β u B :=
    SourceCharts.of_tendsto D.tendsto_form (Eventually.of_forall bound)
  refine source_interpolate lo ha hab (add_nonneg hB hB)
    (fun n => (bound n).sub lim) ?_ ε he
  intro η hη
  filter_upwards [D.source_values_uniform P ν hβ hb hη] with n hn c h _ h1 ok
  exact hn c h h1 ok

end Ricci5.Kummer.RealGeometry.Localize.Smoothing
