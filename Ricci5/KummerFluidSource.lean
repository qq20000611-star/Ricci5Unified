import Ricci5.KummerFluidLocal

/-! # Agreement of the recentered source with its metric coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Fluid

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback Change)
open BaseMetric (placed tangent height lateral)
open HeatGauge (eu)
open Canvas (Room frame decode sample point sectionAt plate)
open AxialFamily (patch fits)
open Nonlinear (Solution)
open Epoch (stop region line perturb law)
open Osculate (Curve)
variable [FlatShape] {L : Kummer.Main.Setup} {l : ℝ} {A : Site}
  {z : Y} {t : ℝ} {X : FiveManifold} {p : Room}

variable (s₀ : Solution L l)

omit [FlatShape] in
theorem source_ext {G H : Form Room}
    (d : ∀ i j, G (frame.e i) (frame.e j) = H (frame.e i) (frame.e j)) : G = H := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  rw [←frame.expand x,←frame.expand y]
  simp only [map_sum,map_smul,sum_apply,smul_apply,d]

theorem source_raw {x : Space5} (m : (t,eu x) ∈ region L A) :
    (Weld.state s₀ A (t,eu x)).g.val =
      Relabel.twist tangent (Spatial.form (HeatGauge.field (law s₀ A).m t x)) := by
  apply source_ext
  intro i j
  rw [Relabel.twist_apply]
  change _ = Spatial.form _ (tangent (tangent.symm (Spatial.unit i)))
    (tangent (tangent.symm (Spatial.unit j)))
  rw [tangent.apply_symm_apply,tangent.apply_symm_apply,Spatial.entry,Cliff.actual s₀ m]

theorem source_at (m : z ∈ region L A) :
    source s₀ A z =ᶠ[𝓝 (0,lateral z.2)] fun p =>
      Relabel.twist tangent (Spatial.form (HeatGauge.field (law s₀ A).m z.1
        (tangent (Canvas.recenter (height z.2) p)))) := by
  have t : Tendsto (fun p => (z.1,point (height z.2) p)) (𝓝 (0,lateral z.2)) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds (Canvas.near z.2)
  filter_upwards [t.eventually ((Epoch.interior L A).openSet.eventually_mem m)] with p d
  rw [source_eq]
  exact source_raw s₀ d

end Ricci5.Fluid
