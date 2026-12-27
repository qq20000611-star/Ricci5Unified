import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitScalePost

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instScaleMetricOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {d D B ε : ℝ}

theorem ScaleChart.weight_gain (b : ScaleChart d D) : b.weight ≤ gain b.a := by
  apply le_of_sq_le_sq _ (Real.rpow_pos_of_pos b.ha _).le
  rw [b.weight_sq]
  exact (localError_size b.ha b.y).2.1

theorem ScaleChart.weight_le_one (b : ScaleChart d D) (h : b.small) : b.weight ≤ 1 :=
  b.weight_gain.trans (Real.rpow_le_one b.ha.le (h.1.trans core_le_one)
    (by norm_num))

def ScalePatch.U (z : ScalePatch d D B ε) := z.b.model

def ScalePatch.gap (z : ScalePatch d D B ε) := metricGap (z.U + z.X) z.U

theorem ScalePatch.gap_eq (z : ScalePatch d D B ε) {x : C2} (hx : x ∈ modeBall) :
    z.gap x = postGap metricEntries U X z x := by
  have unit := unitWedge_of_gram z.b.i (z.gram hx)
  funext j k
  simp only [gap,metricGap,postGap,Pi.sub_apply,Function.comp_apply,metricEntries,
    Pi.add_apply,U,unit.canonical_eq]

theorem scale_metric_orders (hd : 0 < d) (hD : 0 < D) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n,
      WeightedInterior (fun z : ScalePatch d D B ε => z.b.weight) ScalePatch.X r n ∧
      WeightedInterior (fun z : ScalePatch d D B ε => z.b.weight) ScalePatch.gap r n := by
  let _ := two_finite
  obtain ⟨G,_,bg⟩ := ScaleChart.model_bounds (D:=D) hd 0
  have hk := unitRegion_compact (G+1)
  obtain ⟨ρ,rp,near⟩ := hk.exists_cthickening_subset_open definite_open
    (fun _ h => (unitRegion_unit h).definite)
  obtain ⟨ε,ep,est⟩ := scale_patch_orders hd hD B
  let τ := min ε (min ρ 1)
  let I := ScalePatch d D B τ
  let u := fun z : I => z.b
  let δ := fun z : I => z.b.weight
  have b (r) (hr : r ∈ Ioo (0:ℝ) (1/2)) (n) : WeightedInterior δ ScalePatch.X r n := by
    obtain ⟨C,cp,bd⟩ := est r hr n
    exact ⟨C,cp,fun z => bd ⟨z.b,z.seq,z.sol,z.small,z.size.trans (min_le_left _ _),z.reg,z.low⟩⟩
  have mem (z : I) (x) (hx : x ∈ modeBall) :
      z.U x ∈ cthickening ρ (unitRegion (G+1)) ∧
      z.U x + z.X x ∈ cthickening ρ (unitRegion (G+1)) := by
    have e : ‖z.X x‖ ≤ B*z.b.weight := by simpa [ScalePatch.X] using z.low x hx 0 (by decide)
    have le := le_min_iff.mp (e.trans (z.size.trans (min_le_right _ _)))
    have h : z.U x + z.X x ∈ unitRegion (G+1) :=
      gram_region z.b.i (z.gram hx) ((norm_add_le _ _).trans
        (add_le_add (bg z.b x hx [] (by simp [Short]) le_rfl) le.2))
    constructor
    · apply mem_cthickening_of_dist_le _ _ _ _ h
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
      exact le.1
    exact mem_cthickening_of_dist_le _ _ _ _ h (by simpa using rp.le)
  have post := weighted_composition (Φ:=metricEntries) (U:=ScalePatch.U) (X:=ScalePatch.X)
    (δ:=δ) (hk.cthickening (r:=ρ)) (fun x hx => DefiniteFrame.entries_smooth (near hx))
    (fun z => z.b.weight_pos) (fun z => z.b.weight_le_one z.small) mem
    (fun z => z.reg) (fun z x _ => z.b.model_smooth x)
    (fun n => (ScaleChart.model_uniform hd n).reindex u) b
  refine ⟨τ,lt_min ep (lt_min rp one_pos),?_⟩
  intro r hr n
  obtain ⟨C,cp,bd⟩ := post r hr n
  refine ⟨b r hr n,C,cp,?_⟩
  intro z j hj x hx
  have eq (y) (hy : y ∈ ball (0:C2) r) : iteratedFDeriv ℝ j z.gap y =
      iteratedFDeriv ℝ j (postGap metricEntries ScalePatch.U ScalePatch.X z) y := by
    have ge : z.gap =ᶠ[𝓝 y] postGap metricEntries ScalePatch.U ScalePatch.X z := by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hr.2.le hy)] with w hw
      exact z.gap_eq hw
    exact (ge.iteratedFDeriv ℝ j).eq_of_nhds
  rw [eq x hx]
  exact ⟨(bd z j hj x hx).1,fun y hy α ha => by rw [eq y hy];exact (bd z j hj x hx).2 y hy α ha⟩

end Ricci5.Kummer.Forms.IndependentMarking
