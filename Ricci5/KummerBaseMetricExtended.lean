import Ricci5.KummerBaseMetricPath

/-! # Regularity and positivity of the assembled axial family on every active coordinate set -/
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

structure AdmissiblePeriod (T α : ℝ) (f : Path) : Prop where
  band : ∀ t y, Mark.Band (f t y)
  even : ∀ t y, f t (y⁻¹) = f t y
  regular : ∀ z ∈ slab T, ∀ i, Second T α (fun z => period f z i) z

omit [FlatShape] in
theorem stack_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : X} {F : X → Mark.Tensor} (d : ContDiffAt ℝ ∞ F q) (c : J) :
    ContDiffAt ℝ ∞ (fun p => stack (F p) c) q := by
  let i := eu (Spatial.unit c.val.1)
  let j := eu (Spatial.unit c.val.2)
  change ContDiffAt ℝ ∞ (fun p => block (F p) (Spatial.unit c.val.1) (Spatial.unit c.val.2)) _
  simp only [block_eval]
  exact contDiffAt_const.add ((d.clm_apply (contDiffAt_const (c:=lateral i))).clm_apply
    (contDiffAt_const (c:=lateral j)))

theorem good_regular (s : Fits S) (k : Fraction α) (r : 0 < T) (h : AdmissiblePeriod T α f)
    (m : z.2 ∈ domain S a) (e : z ∈ slab T) (c : J) :
    Second T α (a.take (reference s f) c) z := by
  let F (p : Spin × E) := localBase S p.1 a (lateral p.2) c
  have d : ContDiffAt ℝ ∞ F (period f z,z.2) := by
    have l : ContDiffAt ℝ ∞ (fun p : Spin × E => lateral p.2) (period f z,z.2) :=
      contDiffAt_fst.comp _ (flat.symm.contDiff.contDiffAt.comp _ contDiffAt_snd)
    exact stack_smooth (Collar.descent_smooth (f:=Prod.fst) s (h.band _ _)
      contDiffAt_fst l a.index).1 c
  refine (Calculus.spatial_post (f:=F) k r (h.regular z e)
    (d.of_le (by simp))).congr ?_
  filter_upwards [continuousAt_snd.eventually ((domain_open S a).mem_nhds m)] with y b
  exact (congrFun (read_reference (z:=y) (f:=f) s (h.band _ _) b) c).symm

theorem definite (s : Fits S) (h : AdmissiblePeriod T α f) :
    PositiveDefinite T (reference s f) := by
  intro a z m _
  exact definite_iff.mp (frozen_pos s (h.band z.1 (a.chart.symm z.2).2) (a.chart.map_target m))

end Ricci5.BaseMetric
