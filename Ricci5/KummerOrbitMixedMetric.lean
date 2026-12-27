import Ricci5.KummerOrbitRelativePost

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
local instance instMixedMetricTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst

theorem metric_threshold {m : ℝ} (mp : 0 < m) (D : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ K : Set ChartTriple, IsCompact K ∧ (∀ x ∈ K, DefiniteFrame x) ∧
      ∀ {B ε : ℝ}, ε ≤ τ → ∀ z : ScalePatch m D B ε, ∀ x ∈ modeBall,
        z.U x ∈ K ∧ z.U x + z.X x ∈ K := by
  let _ := two_finite
  obtain ⟨G,_,bg⟩ := ScaleChart.model_bounds (D:=D) mp 0
  have hk := unitRegion_compact (G+1)
  obtain ⟨ρ,rp,near⟩ := hk.exists_cthickening_subset_open definite_open
    (fun _ h => (unitRegion_unit h).definite)
  refine ⟨min ρ 1,lt_min rp one_pos,_,hk.cthickening (r:=ρ),fun _ h => near h,?_⟩
  intro B ε he z x hx
  have e : ‖z.X x‖ ≤ B*z.b.weight := by simpa [ScalePatch.X] using z.low x hx 0 (by decide)
  have le := le_min_iff.mp (e.trans (z.size.trans he))
  have h : z.U x + z.X x ∈ unitRegion (G+1) :=
    gram_region z.b.i (z.gram hx) ((norm_add_le _ _).trans
      (add_le_add (bg z.b x hx [] (by simp [Short]) le_rfl) le.2))
  constructor
  · apply mem_cthickening_of_dist_le _ _ _ _ h
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact le.1
  exact mem_cthickening_of_dist_le _ _ _ _ h (by simpa using rp.le)

variable {c : JetConstants} {k : ℕ}

def MixedIndex.W (i : MixedIndex c k) := i.b.site.background i.a.M i.a.A
def MixedIndex.Z (i : MixedIndex c k) := chartView (solutionField i.a.T) i.b.site
def MixedIndex.center (i : MixedIndex c k) := i.a.u

theorem mixed_background (c : JetConstants) (k : ℕ) :
    ParamBounds (fun _ => 1) (MixedIndex.center (c:=c) (k:=k)) MixedIndex.W := by
  constructor
  · intro i x hx
    exact i.a.data.background_reg c.dp i.b.site _ ⟨i.a.hu,hx⟩
  intro m l hs hl r hr n
  refine ⟨c.bg m n,c.bgp _ _,?_⟩
  intro i w hw len x hx
  rw [mul_one]
  exact (i.a.bg i.b i.h m n (l i) (hs i) (hl i) x (closedBall_subset_ball hr.2 hx)).2 w hw len

theorem mixed_correction (c : JetConstants) (k : ℕ) :
    ParamBounds MixedIndex.δ (MixedIndex.center (c:=c) (k:=k)) MixedIndex.Z := by
  constructor
  · intro i x hx
    exact (i.a.joint i.b.site (i.a.act i.h)).1.contDiffAt ((spatialDomain_open _).mem_nhds
      (show (i.a.u,x) ∈ spatialDomain (c.d/2) from ⟨i.a.hu,hx⟩))
  intro m l hs hl r hr n
  obtain ⟨B,bp,bd⟩ := (mixed_orders c m).2 r hr n
  exact ⟨B,bp,fun i w hw len x hx => (bd i.a i.b i.h (l i) (hs i) (hl i) x hx).2 w hw len⟩

theorem MixedIndex.metric_germ (i : MixedIndex c k) (x : C2) (hx : x ∈ modeBall) :
    metricDifferenceAt i.W i.Z =ᶠ[𝓝 (i.center,x)] relativeGap metricEntries i.W i.Z := by
  have mem : (i.center,x) ∈ spatialDomain (c.d/2) := ⟨i.a.hu,hx⟩
  filter_upwards [(spatialDomain_open _).mem_nhds mem] with w hw
  have sub : w.1 ∈ closedBall (0:Labels) c.d :=
    ball_subset_closedBall (ball_subset_ball (half_le_self c.dp.le) hw.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pt⟩ := i.a.data.sol w.1 sub
  let b := i.b.site
  have h : UnitWedge (i.W w + i.Z w) := unitWedge_of_gram b.i
    (pt.local_gram b.i b.o b.hr b.ht (i.a.act i.h w.1 sub hw.2))
  funext j l
  simp only [metricDifferenceAt,relativeGap,Pi.sub_apply,Function.comp_apply,Pi.add_apply,
    metricEntries,h.canonical_eq]

theorem mixed_metric_constants (c : JetConstants) {K : Set ChartTriple}
    (hk : IsCompact K) (de : ∀ x ∈ K, DefiniteFrame x)
    (mem : ∀ z : ScalePatch c.m c.D c.B c.ε, ∀ x ∈ modeBall, z.U x ∈ K ∧ z.U x + z.X x ∈ K)
    (k : ℕ) :
    ∃ L : ℕ → ℝ, (∀ n, 0 ≤ L n) ∧ ∀ i : MixedIndex c k,
      WeightedSpatialOrders (fun x => relativeJet i.l (metricDifferenceAt i.W i.Z) (i.center,x))
        L i.b.a i.b.y := by
  let _ := two_finite
  have range : PostRange K (MixedIndex.center (c:=c) (k:=k)) MixedIndex.W MixedIndex.Z := by
    intro r hr
    refine ⟨K,hk,Subset.rfl,?_⟩
    intro i x hx
    have eq : i.W (i.center,x) = i.patch.U x := by
      change _ = i.b.model x
      unfold ScaleChart.model
      rw [i.h.em,i.h.ea]
      rfl
    rw [eq]
    exact mem i.patch x (closedBall_subset_ball hr.2 hx)
  obtain ⟨L,lp,bd⟩ := weighted_relative_post (fun i : MixedIndex c k => i.b.a) (fun i => i.b.y)
    (δ:=MixedIndex.δ) (fun _ => rfl) (fun i => i.b.weight_pos)
    (fun i => i.b.weight_le_one i.h.small) (Φ:=metricEntries)
    (fun x hx => (de x hx).entries_smooth) (mixed_background c k) (mixed_correction c k)
    range k MixedIndex.l MixedIndex.hs MixedIndex.len
  exact ⟨L,lp,fun i => (bd i).local_congr fun x hx =>
    (relativeJet_germ i.l (i.metric_germ x hx)).self_of_nhds⟩

end Ricci5.Kummer.Forms.IndependentMarking
