import Ricci5.KummerOrbitRingMass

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
local instance instRingCoverTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst

variable {P : BackgroundScale} {R m D r θ U : ℝ} {S : Set Labels} {s : Labels → ModeSlice P R}
    {z : ScaleChart m D} {i : Tip} {B K N O : ℕ → ℝ} {l : List ModeIncrement} {u : Labels}

theorem ScaleChart.shrink_width {θ' : ℝ} (h : z.width θ) (hp : 0 < θ') (le : θ' ≤ θ) :
    z.width θ' :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le le 4)
    (show 0 ≤ radiusAt z.a z.y ^ 4 by positivity)).trans h

theorem ScaleChart.cap_collar (z : ScaleChart m D) (hy : z.y ∈ capZone) :
    z.width (1/64) ∧ z.site.active z.M.collarAtlas := by
  have cap : ∃ i j, z.i = .cap i j := by
    rcases z with ⟨M,p,σ,A,h,det,hn,a,ha,strip,y,k,inst,o,r,t,eq,rp,tp,dom,geom⟩
    change y ∈ capZone at hy
    change ∃ i j, k = .cap i j
    cases k with
    | window => exact (geom.1 hy).elim
    | cap i j => exact ⟨i,j,rfl⟩
  obtain ⟨b,j,eq⟩ := cap
  refine ⟨z.cap_width eq,?_⟩
  intro x hx
  refine ⟨z.site.target hx,?_⟩
  have e : z.site.i.active z.M.collarAtlas.atlas.S = univ := by
    change z.i.active _ = _
    rw [eq]; rfl
  rw [e]
  trivial

theorem ScaleChart.collar_window (z : ScaleChart m D) (za : z.a = R^8)
    (ht : 0 < θ) (hy : z.y ∉ capZone) (h : z.M.collarAtlas.OuterWindow R θ z.y) :
    ∃ b : ScaleChart m D, b.a = R^8 ∧ b.M = z.M ∧ b.y = z.y ∧
      b.width θ ∧ b.site.active b.M.collarAtlas := by
  obtain ⟨_,w,inst,o,eq,dom⟩ := h
  let i := ChartIndex.window w
  let r := θ * radiusAt z.a z.y
  have rp : 0 < r := mul_pos ht (z.ha.trans_le (radius_lower z.ha z.y))
  have a : closedBall (0:C2) 2 ⊆ z.M.collarAtlas.zoomDomain i o r r := by
    unfold r
    rw [za]
    exact dom
  have d : closedBall (0:C2) 2 ⊆ z.M.zoomDomain i o r r := by
    intro x hx
    refine ⟨(a hx).1,?_⟩
    have hx' : i.chart.symm (zoom o r r x) ∈ exterior z.M.collarAtlas.atlas.S := (a hx).2
    change i.chart.symm (zoom o r r x) ∈ exterior z.M.atlas.S
    intro b hb
    have le : z.M.atlas.S ≤ z.M.collarAtlas.atlas.S := le_max_left _ _
    exact hx' b ⟨hb.1,hb.2.trans (mul_le_mul_of_nonneg_left le (by norm_num))⟩
  let b : ScaleChart m D := ⟨z.M,z.p,z.s,z.A,z.h,z.det,z.hn,z.a,z.ha,z.strip,z.y,
    i,inst,o,r,r,eq,rp,rp,d,⟨hy,rfl⟩⟩
  refine ⟨b,za,rfl,rfl,?_,?_⟩
  · change θ^4 * radiusAt z.a z.y ^ 4 ≤ (r*r)^2
    exact le_of_eq (by unfold r; ring)
  · exact ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans a)

/-- A cover compatible with the support of the fixed comparison forms. -/
theorem collar_chart_cover :
    ∃ θ ε : ℝ, 0 < θ ∧ 0 < ε ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {P m D},
      (∀ y, ∃ z : ScaleChart m D, z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y) →
      ∀ y, ∃ z : ScaleChart m D, z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧
        z.width θ ∧ z.site.active z.M.collarAtlas := by
  obtain ⟨θ,ε,tp,ep,cover⟩ := fixed_outer_windows
  have mp : 0 < min (1/64:ℝ) θ := lt_min (by norm_num) tp
  refine ⟨_,ε,mp,ep,?_⟩
  intro R hr P m D sites y
  obtain ⟨z,za,hm,zy⟩ := sites y
  by_cases hy : z.y ∈ capZone
  · obtain ⟨wide,act⟩ := z.cap_collar hy
    exact ⟨z,za,hm,zy,ScaleChart.shrink_width wide mp (min_le_left _ _),act⟩
  obtain ⟨b,ba,bm,by',wide,act⟩ := z.collar_window za tp hy (cover R hr _ _ hy)
  exact ⟨b,ba,by rw [bm,hm],by'.trans zy,ScaleChart.shrink_width wide mp (min_le_right _ _),act⟩


def DiskMassOrders (S : Set Labels) (F : Labels → C2 → Two) (W : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ r < (1:ℝ)/4,
    (∀ l u, ModeGrid S l u → DiskMassBound r (fun x => modeDelta l (fun v => F v x) u)
      (W l.length * a^2)) ∧
    ∀ u ∈ S, ∀ l, ShortLabels l →
      DiskMassBound r (fun x => labelJet l (fun v => F v x) u) (W l.length * a^2)

theorem DiskMassOrders.of_grid {F : Labels → C2 → Two} {W : ℕ → ℝ} {a : ℝ}
    (op : IsOpen S) (sm : ∀ x ∈ ball (0:C2) (1/4), ContDiffOn ℝ ∞ (fun v => F v x) S)
    (bd : ∀ r < (1:ℝ)/4, ∀ l u, ModeGrid S l u →
      DiskMassBound r (fun x => modeDelta l (fun v => F v x) u) (W l.length * a^2)) :
    DiskMassOrders S F W a := by
  intro r hr
  refine ⟨bd r hr,?_⟩
  intro u hu l sh
  apply disk_jet_mass op (fun x hx => sm x (closedBall_subset_ball hr hx)) hu sh
  intro t grid len
  rw [←len]
  exact bd r hr t u grid

def capMassCost (D θ U : ℝ) (K N O B : ℕ → ℝ) (n : ℕ) :=
  max (ringMassCost D θ U (K n + N n) (O n + N n) (B n))
    (ringMassCost D θ U (K n) (O n) (B n))

theorem RingGridBound.disk_orders (h : RingGridBound s S m D B)
    (bp : ∀ n, 0 ≤ B n) (np : ∀ n, 0 ≤ N n) (opos : ∀ n, 0 ≤ O n)
    (za : z.a = R^8) (hm : z.M.atlas = P) (act : z.site.active z.M.collarAtlas)
    (wide : z.width θ) (ht : 0 < θ) (upper : radiusAt z.a z.y ≤ U) (al : z.a ≤ 1)
    (op : IsOpen S) (cv : Convex ℝ S) (j : ModeJoint s S z.site)
    (w : ComparisonWindowOrders s S z.site K N O) (i : Tip) :
    DiskMassOrders S (z.site.omega s i) (capMassCost D θ U K N O B) (normalWeight z i) ∧
    DiskMassOrders S (z.site.harmonicRead s i) (capMassCost D θ U K N O B) (normalWeight z i) := by
  obtain ⟨o,a,eo,ea⟩ := w.disk_fields j op i
  obtain ⟨so,sa,_,_⟩ := j.slices op i
  refine ⟨DiskMassOrders.of_grid op so ?_,DiskMassOrders.of_grid op sa ?_⟩
  · intro r hr t v g
    have le : K t.length + (R^8)^2 * N t.length ≤ K t.length + N t.length := by
      rw [←za]
      exact add_le_add le_rfl (mul_le_of_le_one_left (np _) (pow_le_one₀ z.ha.le al))
    exact (h.mass (O:=O+N) bp za hm act wide ht upper op cv hr o eo g le
      (add_nonneg (opos _) (np _))).mono
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro r hr t v g
    exact (h.mass (O:=O) bp za hm act wide ht upper op cv hr a ea g le_rfl (opos _)).mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end Ricci5.Kummer.Forms.IndependentMarking
