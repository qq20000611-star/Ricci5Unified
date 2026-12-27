import Ricci5.KummerOrbitTangentPost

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
local instance instMetricRateTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {d D B ε U c C r : ℝ} {J : ℕ → ℝ}

def FirstPatch.metricRate (a : FirstPatch d D B ε U J c C r) (x : C2) :=
  fderiv ℝ metricEntries (a.z.U x + a.z.X x) (a.V x + a.Y x) -
    fderiv ℝ metricEntries (a.z.U x) (a.V x)

theorem interior_constants {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → ℝ) (y : ι → Resolved) (F : ι → C2 → E)
    (h : ∀ n, WeightedInterior (fun i => errorSize (a i) / physicalWeight (a i) (y i))
      F (1/4) n) :
    ∃ L : ℕ → ℝ, (∀ n, 0 ≤ L n) ∧ ∀ i, WeightedSpatialOrders (F i) L (a i) (y i) := by
  choose L lp bd using h
  refine ⟨L,lp,?_⟩
  intro i n x hx M
  unfold M
  rw [mul_div_assoc]
  exact bd n i n le_rfl x hx

theorem first_metric_orders (hd : 0 < d) (hD : 0 < D) (up : 0 ≤ U)
    (hc : 0 < c) (C B : ℝ) (J : ℕ → ℝ) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∃ L H K N : ℕ → ℝ,
    (∀ n, 0 ≤ L n) ∧ (∀ n, 0 ≤ H n) ∧ (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ N n) ∧
    ∀ a : FirstPatch d D B ε U J c C r,
      (∀ x ∈ modeBall, DefiniteFrame (a.z.U x)) ∧
      WeightedSpatialOrders a.z.X L a.z.b.a a.z.b.y ∧
      WeightedSpatialOrders a.z.gap H a.z.b.a a.z.b.y ∧
      WeightedSpatialOrders a.Y K a.z.b.a a.z.b.y ∧
      WeightedSpatialOrders a.metricRate N a.z.b.a a.z.b.y := by
  let _ := two_finite
  obtain ⟨G,_,bg⟩ := ScaleChart.model_bounds (D:=D) hd 0
  have hk := unitRegion_compact (G+1)
  obtain ⟨ρ,rp,near⟩ := hk.exists_cthickening_subset_open definite_open
    (fun _ h => (unitRegion_unit h).definite)
  obtain ⟨ε,r,ep,pr,lin⟩ := first_patch_interior hd hD up hc C B J
  obtain ⟨η,hp,est⟩ := scale_metric_orders hd hD B
  let τ := min ε (min η (min ρ 1))
  let I := FirstPatch d D B τ U J c C r
  let z : I → ScalePatch d D B η := fun a =>
    ⟨a.z.b,a.z.seq,a.z.sol,a.z.small,a.z.size.trans
      ((min_le_right _ _).trans (min_le_left _ _)),a.z.reg,a.z.low⟩
  let t : I → FirstPatch d D B ε U J c C r := fun a =>
    { a with z := ⟨a.z.b,a.z.seq,a.z.sol,a.z.small,a.z.size.trans (min_le_left _ _),
        a.z.reg,a.z.low⟩ }
  let δ : I → ℝ := fun a => a.z.b.weight
  let X := fun a : I => a.z.X
  let W := fun a : I => a.z.U
  have bx (l) (hl : l ∈ Ioo (0:ℝ) (1/2)) (n) : WeightedInterior δ X l n := by
    obtain ⟨A,ap,bd⟩ := (est l hl n).1
    exact ⟨A,ap,fun a => bd (z a)⟩
  have by' (l) (hl : l ∈ Ioo (0:ℝ) (1/2)) (n) :
      WeightedInterior δ FirstPatch.Y l n := by
    obtain ⟨A,ap,bd⟩ := lin l hl n
    exact ⟨A,ap,fun a => bd (t a)⟩
  have bv (n) : UniformJetSup (fun a : I => a.V) n := by
    intro l hl
    exact ⟨J n ^ 2,sq_nonneg _,fun a w hs len x hx => pow_le_pow_left₀ (norm_nonneg _)
      (a.bd n x (closedBall_subset_ball hl.2 hx) w hs len) 2⟩
  have mem (a : I) (x) (hx : x ∈ modeBall) :
      W a x ∈ cthickening ρ (unitRegion (G+1)) ∧
      W a x + X a x ∈ cthickening ρ (unitRegion (G+1)) := by
    have e : ‖a.z.X x‖ ≤ B*a.z.b.weight := by simpa [ScalePatch.X] using a.z.low x hx 0 (by decide)
    have le := le_min_iff.mp (e.trans (a.z.size.trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    have h : W a x + X a x ∈ unitRegion (G+1) :=
      gram_region a.z.b.i (a.z.gram hx) ((norm_add_le _ _).trans
        (add_le_add (bg a.z.b x hx [] (by simp [Short]) le_rfl) le.2))
    constructor
    · apply mem_cthickening_of_dist_le _ _ _ _ h
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
      exact le.1
    exact mem_cthickening_of_dist_le _ _ _ _ h (by simpa using rp.le)
  have post := weighted_tangent_post (Φ:=metricEntries) (U:=W) (X:=X) (δ:=δ)
    (V:=FirstPatch.V) (Y:=FirstPatch.Y) (hk.cthickening (r:=ρ))
    (fun _ hx => DefiniteFrame.entries_smooth (near hx))
    (fun a => a.z.b.weight_pos) (fun a => a.z.b.weight_le_one a.z.small) mem
    (fun a x _ => a.z.b.model_smooth x) (fun a => a.sm) (fun a => a.z.reg)
    (fun a => a.cl.reg) (fun n => (ScaleChart.model_uniform hd n).reindex
      (fun a : I => a.z.b)) bv bx by'
  have hq : (1/4:ℝ) ∈ Ioo (0:ℝ) (1/2) := by constructor <;> norm_num
  obtain ⟨L,lp,x⟩ := ScalePatch.constants (fun n => (est _ hq n).1)
  obtain ⟨H,hh,g⟩ := ScalePatch.constants (fun n => (est _ hq n).2)
  obtain ⟨K,kp,y⟩ := interior_constants (fun a : I => a.z.b.a) (fun a => a.z.b.y)
    FirstPatch.Y (by' _ hq)
  obtain ⟨N,np,m⟩ := interior_constants (fun a : I => a.z.b.a) (fun a => a.z.b.y)
    FirstPatch.metricRate (post _ hq)
  exact ⟨τ,r,lt_min ep (lt_min hp (lt_min rp one_pos)),pr,L,H,K,N,lp,hh,kp,np,
    fun a => ⟨fun w hw => near (mem a w hw).1,x (z a),g (z a),y a,m a⟩⟩


theorem WeightedSpatialOrders.local_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : C2 → E} {a : ℝ} {y : Resolved} (h : WeightedSpatialOrders f J a y)
    (e : ∀ x ∈ modeBall, g x = f x) : WeightedSpatialOrders g J a y := by
  intro n x hx L
  have eq (w) (hw : w ∈ ball (0:C2) (1/4)) :
      iteratedFDeriv ℝ n g w = iteratedFDeriv ℝ n f w := by
    have m : w ∈ modeBall := ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2) hw
    have t : g =ᶠ[𝓝 w] f := Eventually.mono (isOpen_ball.mem_nhds m) e
    exact (t.iteratedFDeriv ℝ n).eq_of_nhds
  rw [eq x hx]
  exact ⟨(h n x hx).1,fun z hz α ha => by rw [eq z hz];exact (h n x hx).2 z hz α ha⟩

def metricDifferenceAt (W X : Labels × C2 → ChartTriple) (z : Labels × C2) :=
  (fun i j => tripleMetric (W z + X z) (oriented i) (oriented j)) - metricEntries (W z)

theorem metricDifferenceAt_rate (W X : Labels × C2 → ChartTriple) {z : Labels × C2}
    (sw : DifferentiableAt ℝ W z) (sx : DifferentiableAt ℝ X z)
    (dw : DefiniteFrame (W z)) (unit : ∀ᶠ w in 𝓝 z, UnitWedge (W w + X w))
    (v : Labels × C2) :
    fderiv ℝ (metricDifferenceAt W X) z v =
      fderiv ℝ metricEntries (W z + X z) (fderiv ℝ W z v + fderiv ℝ X z v) -
        fderiv ℝ metricEntries (W z) (fderiv ℝ W z v) := by
  have f := (unit.self_of_nhds.definite.entries_smooth.differentiableAt (by simp)).hasFDerivAt
  have g := (dw.entries_smooth.differentiableAt (by simp)).hasFDerivAt
  have e : metricDifferenceAt W X =ᶠ[𝓝 z] (metricEntries ∘ (W + X) - metricEntries ∘ W) := by
    filter_upwards [unit] with w hw
    funext i j
    simp only [metricDifferenceAt,Pi.sub_apply,Function.comp_apply,Pi.add_apply,metricEntries,
      hw.canonical_eq]
  have h := ((f.comp z (sw.hasFDerivAt.add sx.hasFDerivAt)).sub
    (g.comp z sw.hasFDerivAt)).congr_of_eventuallyEq e
  exact DFunLike.congr_fun h.fderiv v

end Ricci5.Kummer.Forms.IndependentMarking
