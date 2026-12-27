import Ricci5.KummerFrozenSmooth

/-! # Smooth dependence of the spatial two-jet at a fixed axial parameter -/
set_option maxHeartbeats 900000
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

omit [FlatShape] in
theorem partial_regular {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {G : Spin → X → Z} {p : Spin × X}
    (h : ContDiffAt ℝ ∞ (Function.uncurry G) p) :
    ContDiffAt ℝ ∞ (fun r : Spin × X => fderiv ℝ (G r.1) r.2) p := by
  apply ContDiffAt.fderiv (f:=fun r : Spin × X => G r.1) (g:=Prod.snd) _ contDiffAt_snd
    (n:=∞) (by simp)
  exact h.comp (p,p.2) (g:=Function.uncurry G) (f:=fun q => (q.1.1,q.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

def frozenField (s : Fits S) (a : Site) (v : Spin) :=
  ProductAtlas.field (a.take (model s v)) 0

theorem jet_smooth (s : Fits S) (h : Mark.Band v) (m : x ∈ a.chart.target) :
    ContDiffAt ℝ ∞ (fun p : Spin × E => spatial (frozenField s a p.1) (eu.symm p.2)) (v,x) := by
  have r : ContDiffAt ℝ ∞ (Function.uncurry (frozenField s a)) (v,eu.symm x) := by
    have l : ContDiffAt ℝ ∞ (fun p : Spin × Space5 => table s a (p.1,eu p.2)) (v,eu.symm x) := by
      have n : eu (eu.symm x) ∈ a.chart.target := by simpa
      exact (joint s h n).comp (v,eu.symm x) (g:=table s a) (f:=fun p => (p.1,eu p.2))
        (contDiffAt_fst.prodMk (eu.contDiff.contDiffAt.comp _ contDiffAt_snd))
    exact Spatial.smooth (G:=fun p : Spin × Space5 => sq (table s a (p.1,eu p.2)))
      (fun i j => contDiffAt_pi.mp l (key i j))
  have d := partial_regular r
  have e := partial_regular (G:=fun w => fderiv ℝ (frozenField s a w)) d
  have l := r.prodMk (d.prodMk e)
  exact l.comp (v,x) (f:=fun p => (p.1,eu.symm p.2))
    (contDiffAt_fst.prodMk (eu.symm.contDiff.contDiffAt.comp _ contDiffAt_snd))

end Ricci5.Frozen
