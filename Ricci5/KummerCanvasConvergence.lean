import Ricci5.KummerCanvasSupply
import Ricci5.KummerMomentFlowExtract

/-! # Transporting moving-point convergence across the active atlas cover -/
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Canvas

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

variable {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} 
    {V W : J → Field} {z : Y} {a : E} {j : J}
open Cylinder Upgrade
open Spatial (unit)
variable {I : Type*} {d : Filter I} {D : I → J → Field}
    {R : J → Field} {f : Path} {F : I → Path}
variable [FlatShape] {A B : Site} {P Q : FiveManifold} {U : Tensor}
    {i : ChartIndex} {S : ℝ} {v : I → Tensor}

omit [FlatShape] in
theorem assign_limit {L : I → ProductAtlas.End} {l : ProductAtlas.End}
    {G : I → Fibre} {g : Fibre} (p : Tendsto L d (𝓝 l)) (q : Tendsto G d (𝓝 g)) :
    Tendsto (fun i => ProductAtlas.assign (L i) (G i)) d (𝓝 (ProductAtlas.assign l g)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  have t := (assign_smooth (x:=(l,g)) (L:=Prod.fst) (M:=Prod.snd)
    contDiffAt_fst contDiffAt_snd j).continuousAt.tendsto.comp (p.prodMk_nhds q)
  exact t

theorem extend (h : Collar.Fits S)
    (k : ∀ B : Site, ∀ x ∈ BaseMetric.domain S B,
      Tendsto (fun w : I × E => live (B.take (v w.1)) (t,w.2))
        (d ×ˢ 𝓝 x) (𝓝 (live (B.take U) (t,x)))) :
    MomentFlow.Follows d t (fun i => CapRead.views (v i)) (CapRead.views U) := by
  intro A x m
  obtain ⟨B,n⟩ := BaseMetric.exists_good h (A.chart.symm x)
  have b := Site.smooth m n.1
  have r := (k B _ (BaseMetric.domain_mem n)).comp
    ((tendsto_fst (g:=𝓝 x) (f:=d)).prodMk (b.continuousAt.tendsto.comp tendsto_snd))
  have l := (b.fderiv_right (m:=∞) (by simp)).continuousAt.tendsto.comp (tendsto_snd (f:=d))
  change Tendsto _ _ (𝓝 (live (A.take U) (t,x)))
  rw [BaseMetric.between m n.1]
  apply (assign_limit l r).congr'
  filter_upwards [tendsto_snd.eventually (A.chart.open_target.mem_nhds m),
    tendsto_snd.eventually ((A.chart.continuousAt_symm m).eventually
      (B.chart.open_source.mem_nhds n.1))] with w ma mb
  exact (BaseMetric.between ma mb (v w.1) t).symm

end Ricci5.Canvas
