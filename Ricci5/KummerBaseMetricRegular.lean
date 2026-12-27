import Ricci5.KummerBaseMetricExtended

/-! # Propagation of parabolic regularity from the active coordinates to arbitrary frames -/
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

variable {f : Path} {U : Tensor}

theorem between (m : x ∈ a.chart.target) (n : a.chart.symm x ∈ b.chart.source)
    (U : Tensor) (t : ℝ) :
    live (a.take U) (t,x) = assign (fderiv ℝ (a.convert b) x)
      (live (b.take U) (t,a.convert b x)) := by
  have e := transports (a.chart.map_target m) n U
  change ∀ᶠ u in 𝓝 (a.chart (a.chart.symm x)), ∀ s,
    live (a.take U) (s,u) = assign (fderiv ℝ (a.convert b) u)
      (live (b.take U) (s,a.convert b u)) at e
  rw [a.chart.right_inv m] at e
  exact e.self_of_nhds t

theorem from_active (k : Fraction α) (r : 0 < T) (s : Fits S)
    (h : ∀ (a : Site) (z : Y), z.2 ∈ domain S a → z ∈ slab T →
      ∀ c, Second T α (a.take U c) z) : RegularField T α U := by
  intro a z m e c
  obtain ⟨b,n⟩ := exists_good s (a.chart.symm z.2)
  have d := Site.smooth m n.1
  have g := h b (change (a.convert b) z) (domain_mem n) e
  let W (i : J) (y : Y) := b.take U i (change (a.convert b) y)
  have v (i : J) : Second T α (W i) z := (g i).comp k (d.of_le (by norm_num))
  let f (p : Fibre × E) := assign (fderiv ℝ (a.convert b) p.2) p.1 c
  have l : ContDiffAt ℝ ∞ f (Calculus.vec W z,z.2) :=
    assign_smooth (x:=(Calculus.vec W z,z.2)) (M:=Prod.fst)
      ((d.fderiv_right (m:=∞) (by simp)).comp (Calculus.vec W z,z.2) contDiffAt_snd) contDiffAt_fst c
  refine (Calculus.spatial_post k r v (f:=f) (l.of_le (by simp))).congr ?_
  filter_upwards [continuousAt_snd.eventually (a.chart.open_target.mem_nhds m),
    continuousAt_snd.eventually ((a.chart.continuousAt_symm m).eventually
      (b.chart.open_source.mem_nhds n.1))] with y i j
  exact (congrFun (between i j U y.1) c).symm

theorem regular (s : Fits S) (k : Fraction α) (r : 0 < T) (h : AdmissiblePeriod T α f) :
    RegularField T α (reference s f) :=
  from_active k r s fun _ _ m e c => good_regular s k r h m e c

end Ricci5.BaseMetric
