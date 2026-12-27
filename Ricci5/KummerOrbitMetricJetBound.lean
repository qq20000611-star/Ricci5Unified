import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitMetricModelJets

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


def metricGap (V U : C2 → ChartTriple) (x : C2) : Fin 4 → Fin 4 → ℝ :=
  (fun i j => tripleMetric (V x) (oriented i) (oriented j)) - metricEntries (U x)

theorem metric_jet_bound (n : ℕ) {G : ℝ} (gp : 0 ≤ G) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ i : ChartIndex, ∀ U V : C2 → ChartTriple,
      (∀ x ∈ modeBall, ∀ j k, formPfCross (V x j) (V x k) /
        (2 * Complex.normSq i.areaCoefficient) = (1:Mat) j k) →
      JetSize n U G → ∀ d ∈ Icc (0:ℝ) ε, JetSize n (V-U) d →
      (∀ x ∈ modeBall, DefiniteFrame (U x)) ∧ JetSize n (metricGap V U) (L*d) := by
  let _ := two_finite
  have hk := unitRegion_compact (1+G)
  have sub : unitRegion (1+G) ⊆ {B | DefiniteFrame B} := fun _ h => (unitRegion_unit h).definite
  obtain ⟨r,rp,near⟩ := hk.exists_cthickening_subset_open definite_open sub
  have ks := hk.cthickening (r:=r)
  obtain ⟨δ,L,dp,lp,est⟩ := jet_variation n ks (Φ:=metricEntries)
    (fun x hx => DefiniteFrame.entries_smooth (near hx)) gp
  refine ⟨min δ (min r 1),L,lt_min dp (lt_min rp one_pos),lp,?_⟩
  intro i U V gram hu d hd err
  obtain ⟨de,dr,du⟩ := (by simpa only [le_min_iff] using hd.2 : d ≤ δ ∧ d ≤ r ∧ d ≤ 1)
  have vmem (x) (hx : x ∈ modeBall) : V x ∈ unitRegion (1+G) := by
    apply gram_region i (gram x hx)
    rw [←sub_add_cancel (V x) (U x)]
    exact (norm_add_le _ _).trans (add_le_add ((err.base x hx).1.trans du) (hu.base x hx).1)
  have umem : MapsTo U modeBall (cthickening r (unitRegion (1+G))) := by
    intro x hx
    apply mem_cthickening_of_dist_le _ _ _ _ (vmem x hx)
    rw [dist_comm,dist_eq_norm]
    exact (err.base x hx).1.trans dr
  have unit (x) (hx : x ∈ modeBall) := unitRegion_unit (vmem x hx)
  refine ⟨fun x hx => near (umem hx),?_⟩
  apply (est U V umem (fun x hx => (unit x hx).definite.entries_smooth) hu d ⟨hd.1,de⟩ err).congr
  intro x hx
  funext j k
  simp only [metricGap,Pi.sub_apply,Function.comp_apply,metricEntries,(unit x hx).canonical_eq]

def MetricSpatial (M : IndependentMarking) (A : Mat) (a θ B D : ℝ)
    (u : ℕ → SmoothPotentialTriple) : Prop :=
  M.ScaleCover a θ fun y i o r t =>
    let U := M.approximateTriple A i o r t
    let V := fun x j => M.localTriple A u i o r t j x
    SpatialBound (V-U) (B*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ)) ∧
    (∀ x ∈ modeBall, DefiniteFrame (U x) ∧ UnitWedge (V x)) ∧
    SpatialBound (metricGap V U) (D*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ))


theorem metric_spatial_estimate {B : ℝ} (bp : 0 ≤ B) (Z : ℝ) :
    ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ ∀ R ∈ Ioo (0:ℝ) δ,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {K q E H θ : ℝ} {u : ℕ → SmoothPotentialTriple},
    M.PointwiseSolution A (R^8) K q E H u →
    M.CapFrameBound (R^8) Z (1/64) → M.SpatialTriple A (R^8) θ B u →
    M.MetricSpatial A (R^8) θ B D u := by
  obtain ⟨F,fp,win⟩ := flat_jets_size
  let G := max Z F
  have gp : 0 ≤ G := le_max_of_le_right fp
  obtain ⟨ε,L,ep,lp,comp⟩ := metric_jet_bound 3 (G:=6*G) (by positivity)
  obtain ⟨δ,dp,small⟩ := gain_small B 1 ep
  refine ⟨L*B,δ,mul_nonneg lp.le bp,dp,?_⟩
  intro R hr M p s h det A hn K q E H θ u sol cap spatial y
  obtain ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,reg⟩ := spatial y
  refine ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,?_⟩
  let U := M.approximateTriple A i o r t
  let V := fun x j => M.localTriple A u i o r t j x
  have gram (x) (hx : x ∈ modeBall) := sol.local_gram i o rp tp
    (dom (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)))
  have ub : JetSize 3 U (6*G) := by
    apply M.approximate_jets h det hn _ _ _ _ gp
    intro x hx l hs hl
    cases i with
    | window w =>
      obtain ⟨_,_,tr⟩ := geom
      subst t
      exact (win M w o rp x l).trans (le_max_right _ _)
    | cap b side =>
      obtain ⟨_,ho,hs',rr,tt⟩ := geom
      have a : o ∈ affineDomain := hs'.trans (by core_bound)
      let z : affineDomain := ⟨o,a⟩
      have yz : chartParam b side z = y :=
        ((ChartIndex.cap b side).chart_symm_param z).symm.trans eq
      have hx' := closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)
      have k := cap b side z ho hs' x hx' l hs (by omega)
      rw [yz] at k
      rw [rr,tt]
      exact k.trans (le_max_left _ _)
  let d := B*(R^8)^(117/32:ℝ)/radiusAt (R^8) y^(5/4:ℝ)
  have ap := pow_pos hr.1 8
  have dn : 0 ≤ d := by
    have pos := ap.trans_le (radius_lower ap y)
    unfold d
    positivity
  have de : d ≤ ε := (scale_error_le ap bp y).trans (small R hr).1.le
  have er : SpatialBound (V-U) d := reg
  obtain ⟨good,est⟩ := comp i U V gram ub d ⟨dn,de⟩ er.jets
  refine ⟨er,fun x hx => ⟨good x hx,unitWedge_of_gram i (gram x hx)⟩,?_⟩
  rw [mul_assoc L B,mul_div_assoc]
  exact est.spatial (mul_nonneg lp.le dn)

end Ricci5.Kummer.Forms.IndependentMarking
