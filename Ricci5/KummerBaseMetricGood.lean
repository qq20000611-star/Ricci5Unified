import Ricci5.KummerBaseMetricJacobian

/-! # Active product charts cover the whole manifold -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BaseMetric

open ProductAtlas Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open Kummer.Residual (Form Space)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
variable {M : Mark.Tensor} {v w : Spin} {x y : E} 
  {S T α t : ℝ} {z : Y}

variable [FlatShape] {p q : FiveManifold} {a b : Site}

open Collar (Fits)
open ProductAtlas.Site

def Good (S : ℝ) (a : Site) (p : FiveManifold) :=
  p ∈ a.chart.source ∧ p.1 ∈ a.index.active S

theorem Good.openSet (S : ℝ) (a : Site) : IsOpen {p | Good S a p} :=
  a.chart.open_source.inter ((ChartIndex.active_open S a.index).preimage continuous_fst)

theorem Good.near (h : Good S a p) : ∀ᶠ q in 𝓝 p, Good S a q :=
  (Good.openSet S a).mem_nhds h

theorem Good.travel (h : Good S a p) (g : G) : Good S (a.moved g) (ProductAtlas.travel g p) :=
  ⟨(matched g h.1).1,(a.index.active_shift S g.toAdd.1 p.1).mpr h.2⟩

theorem exists_good (s : Fits S) (p : FiveManifold) : ∃ a, Good S a p := by
  obtain ⟨i,x,e,m⟩ := active_charts_cover s.fit p.1
  obtain ⟨b,l⟩ := Arc.covers p.2
  let _ : Nonempty i.domain := ⟨x⟩
  let a : Site := ⟨i,inferInstance,b⟩
  refine ⟨a,(a.source _).mpr ⟨?_,l⟩,m⟩
  rw [←e]
  exact i.param_mem_source x

theorem across (s : Fits S) (h : Mark.Band v) (m : Good S a p) (n : Good S b p) :
    Collar.Across S v a.index b.index (a.plane p.1) (b.plane p.1)
      (fderiv ℂ (a.change b) (a.plane p.1)) := by
  let _ := a.avail
  let _ := b.avail
  obtain ⟨x,e⟩ := a.index.source_rep ((a.source p).mp m.1).1
  obtain ⟨y,f⟩ := b.index.source_rep ((b.source p).mp n.1).1
  have g : a.plane p.1 = x.val := by rw [←e]; exact a.index.chart_param x
  have j : b.plane p.1 = y.val := by rw [←f]; exact b.index.chart_param y
  rw [g,j]
  exact Collar.descent s h a.index b.index x y (e.trans f.symm)
    (e.symm ▸ m.2) (f.symm ▸ n.2)

end Ricci5.BaseMetric
