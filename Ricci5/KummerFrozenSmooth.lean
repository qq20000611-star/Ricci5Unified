import Ricci5.KummerFrozenBackground

/-! # All chart readings of the frozen metrics are smooth jointly in period and position -/
set_option maxHeartbeats 180000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Frozen

open Kummer Kummer.AxisHeat Kummer.Residual
open ProductAtlas AtlasHeat Parametrix
open HeatGauge (eu)
open ALE (Spin)
open Collar (Fits)
open BaseMetric (period reference lateral height)
variable [FlatShape] {T S α t : ℝ} {v : Spin} {x : E} {u : Space5} {z : Y}
  {a b : Site} {U W F : Tensor} {f : BaseMetric.Path}

theorem local_smooth (s : Fits S) (h : Mark.Band v) (m : x ∈ BaseMetric.domain S a) :
    ContDiffAt ℝ ∞ (table s a) (v,x) := by
  have l : ContDiffAt ℝ ∞ (fun p : Spin × E => lateral p.2) (v,x) :=
    contDiffAt_fst.comp _ (flat.symm.contDiff.contDiffAt.comp _ contDiffAt_snd)
  have d : ContDiffAt ℝ ∞ (fun p : Spin × E => BaseMetric.localBase S p.1 a (lateral p.2)) (v,x) :=
    contDiffAt_pi.mpr fun c => BaseMetric.stack_smooth
      (Collar.descent_smooth (f:=Prod.fst) s h contDiffAt_fst l a.index).1 c
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually h.nearby,continuousAt_snd.eventually
    ((BaseMetric.domain_open S a).mem_nhds m)] with p j k
  exact active s j k

theorem compare (s : Fits S) (v : Spin) (m : x ∈ a.chart.target)
    (n : a.chart.symm x ∈ b.chart.source) :
    table s a =ᶠ[𝓝 (v,x)] fun p =>
      assign (fderiv ℝ (a.convert b) p.2) (table s b (p.1,a.convert b p.2)) := by
  filter_upwards [continuousAt_snd.eventually (a.chart.open_target.mem_nhds m),
    continuousAt_snd.eventually ((a.chart.continuousAt_symm m).eventually
      (b.chart.open_source.mem_nhds n))] with p i j
  exact BaseMetric.between (a:=a) (b:=b) (x:=p.2) i j (model s p.1) 0

omit [FlatShape] in
theorem resample {f : Spin × E → Fibre} {g : E → E} (d : ContDiffAt ℝ ∞ g x)
    (l : ContDiffAt ℝ ∞ f (v,g x)) :
    ContDiffAt ℝ ∞ (fun p : Spin × E => assign (fderiv ℝ g p.2) (f (p.1,g p.2))) (v,x) := by
  have y := d.comp (v,x) (f:=Prod.snd) contDiffAt_snd
  have z := l.comp (v,x) (f:=fun p => (p.1,g p.2)) (contDiffAt_fst.prodMk y)
  have a := (d.fderiv_right (m:=∞) (by simp)).comp (v,x) (f:=Prod.snd) contDiffAt_snd
  exact contDiffAt_pi.mpr fun c => assign_smooth a z c

theorem joint (s : Fits S) (h : Mark.Band v) (m : x ∈ a.chart.target) :
    ContDiffAt ℝ ∞ (table s a) (v,x) := by
  obtain ⟨b,n⟩ := BaseMetric.exists_good s (a.chart.symm x)
  have N : a.convert b x ∈ BaseMetric.domain S b := BaseMetric.domain_mem n
  exact (resample (g:=a.convert b) (Site.smooth m n.1)
    (local_smooth s h N)).congr_of_eventuallyEq (compare s v m n.1)

end Ricci5.Frozen
