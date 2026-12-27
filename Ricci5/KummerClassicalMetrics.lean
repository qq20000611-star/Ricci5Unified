import Ricci5.KummerBackgroundModels

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local smoothness of the rescaled cutoff metrics. On a fixed compact
cap the metric eventually agrees with the smooth model. In a punctured
cone chart the smooth excess formula works throughout the transition
annulus, independently of the ratio between the two length scales. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder
namespace CutMetric
open HodgeAffine Annular

/-- A single closed neighbourhood gives smooth metric entries for every
sufficiently late member of the sequence. -/
def SmoothMetricAt (p : E) (m : ℕ → SecondOrder.MetricField) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ᶠ n in atTop, ∀ x ∈ closedBall p s, ∀ i k,
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => m n y i k) x

variable {P : ℕ → BackgroundScale}

theorem cap_metric_smooth_at (shr : Shrinking (geometry ∘ P)) (b : Tip) (i : Bool) (p : E) :
    SmoothMetricAt p (fun n => CapBlowup.rescale (P n) ((geometry (P n)).cap b i)) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [background_on_compact (P:=P) shr.ratio _ (isCompact_closedBall p 1)] with n hn
  intro x hx j k
  apply (gram_smooth one_pos j k).contDiffAt.congr_of_eventuallyEq
  filter_upwards [hn x hx] with y hy
  exact congrArg (fun A : Mat => A j k) hy

theorem outer_metric_smooth_at (_shr : Shrinking (geometry ∘ P)) {p : E}
    (_hp : p ∈ Exterior.domain) :
    SmoothMetricAt p (fun n => (geometry (P n)).flat) :=
  ⟨1,one_pos,.of_forall fun _ _ _ _ _ => contDiffAt_const⟩

theorem cone_metric_smooth_at (_shr : Shrinking (geometry ∘ P)) (b : Tip)
    {r : ℕ → ℝ} (_hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n, 0 < r n)
    (_ht : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0)) {p : E} (hp : p ∈ punctured) :
    SmoothMetricAt p (zoom r (fun n => (geometry (P n)).cone b)) := by
  obtain ⟨s,hs,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (punctured_open.mem_nhds hp)
  obtain ⟨M,_,H⟩ := radius_ceiling _ (isCompact_closedBall p s) sub
  refine ⟨s,hs,.of_forall fun n x hx j k => ?_⟩
  let t := ((P n).a/r n)^4
  let q := (t,min ((r n)^2/(P n).S) M)
  have sm := excessMatrix_smooth (w:=(q,x)) (show 0 ≤ t by unfold t; positivity) (H x hx).1 j k
  have d : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => excessMatrix (q,y) j k) x :=
    sm.comp x (contDiffAt_const.prodMk contDiffAt_id)
  apply (((contDiffAt_const (c:=t)).mul d).add (contDiffAt_const (c:=(1:Mat) j k))).congr_of_eventuallyEq
  have cont := (flatNorm_continuous.comp coord.symm.continuous).tendsto x
  filter_upwards [cont.eventually_const_lt (H x hx).1,
    (cont.const_mul M).eventually_const_lt (H x hx).2] with y hy more
  have e := congrArg (fun A : Mat => A j k) (annulus_factor (P n) (rp n) hy more)
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at e
  simp only [zoom,Dilation.metric,Dilation.coord,zero_add]
  exact sub_eq_iff_eq_add.mp e

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
