import Ricci5.KummerOrbitRingCover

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
local instance instRingOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D r θ U : ℝ} {S T : Set Labels} {s : Labels → ModeSlice P R}
    {b : ModeSite} {B K N O W : ℕ → ℝ}

theorem ComparisonWindowOrders.restrict (h : ComparisonWindowOrders s S b K N O)
    (sub : T ⊆ S) : ComparisonWindowOrders s T b K N O := by
  intro i
  obtain ⟨A,X,Y,a,x,y,bd⟩ := h i
  exact ⟨A,X,Y,a.mono sub,x.mono sub,y.mono sub,fun u hu => bd u (sub hu)⟩

theorem ModeJoint.restrict (h : ModeJoint s S b) (sub : T ⊆ S) : ModeJoint s T b := by
  intro i
  obtain ⟨a,c,e⟩ := h i
  exact ⟨a.mono (Set.prod_mono sub (Subset.refl _)),c.mono (Set.prod_mono sub (Subset.refl _)),
    e.mono (Set.prod_mono sub (Subset.refl _))⟩

theorem DiskMassOrders.frechet {F : Labels → C2 → Two} {a : ℝ}
    (h : DiskMassOrders S F W a) (wp : ∀ n, 0 ≤ W n) (op : IsOpen S)
    (c : WindowJetEstimate b S F K) (hr : r < 1/4) :
    DiskJetEstimate S r F (fun n => W n * a^2) := by
  obtain ⟨X,cx,bd⟩ := c
  have sm := ModeSite.disk_smooth (b:=b) (f:=F) op hr
    (fun v hv => (bd v hv).2.1.mono (closedBall_subset_ball hr)) cx (fun v hv => (bd v hv).1)
  obtain ⟨Y,cy,e⟩ := sm
  refine ⟨Y,cy,?_⟩
  intro v hv
  refine ⟨e v hv,?_⟩
  intro n
  have pos := mul_nonneg (wp n) (sq_nonneg a)
  apply (Real.le_sqrt (norm_nonneg _) pos).mp
  apply grid_frechet_bound (cy.contDiffAt (op.mem_nhds hv))
  intro l sh len
  apply modeDelta_jet op cy hv sh
  intro t grid tl
  have eq : (fun x => ‖modeDelta t Y v x‖^2) =ᵐ[diskMeasure r]
      fun x => ‖modeDelta t (fun w => F w x) v‖^2 :=
    (grid.disk_rep e).mono fun x hx => by simp only [hx]
  rw [Real.le_sqrt (norm_nonneg _) pos,window_ltwo_norm,integral_congr_ae eq,←len,←tl]
  exact ((h r hr).1 t v grid).2

def WeightedModeMass (s : Labels → ModeSlice P R) (S : Set Labels) (z : ScaleChart m D)
    (W : ℕ → ℝ) : Prop :=
  ∀ i, DiskMassOrders S (z.site.omega s i) W (normalWeight z i) ∧
    DiskMassOrders S (z.site.harmonicRead s i) W (normalWeight z i) ∧
    ∀ r < (1:ℝ)/4,
      DiskJetEstimate S r (z.site.omega s i) (fun n => W n * normalWeight z i ^ 2) ∧
      DiskJetEstimate S r (z.site.harmonicRead s i) (fun n => W n * normalWeight z i ^ 2)

/-- Uniform all-order parameter estimates on the prescribed family.
The same cover works for all indices, orders and parameter values. -/
theorem prescribed_weighted_mass_data {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ e : ScaleParameters, ∃ Z : ℕ → ℝ, ∃ d r L θ : ℝ, ∃ K N O Q W : ℕ → ℝ,
    0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 < θ ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ N n) ∧ (∀ n, 0 ≤ O n) ∧ (∀ n, 0 ≤ Q n) ∧
    (∀ n, 0 ≤ W n) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (P : BackgroundScale) (s : Labels → ModeSlice P R),
      MarkedScaleData e c Z p s (ball 0 d) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      (∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
        z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧ z.width θ ∧ z.site.active z.M.collarAtlas) ∧
      ∀ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 → z.M.atlas = P →
        z.width θ → z.site.active z.M.collarAtlas →
        (∀ u ∈ ball (0:Labels) d, z.site.active (s u).M) ∧
        z.site.jointTriple s (ball 0 d) ∧ ModeJoint s (ball 0 d) z.site ∧
        ModeFrameOrders s (ball 0 d) z.site Q N ∧
        ComparisonWindowOrders s (ball 0 d) z.site K N O ∧
        WeightedModeMass s (ball 0 d) z W := by
  obtain ⟨ξ,d,r,L,_,_,_,_,_,K,N,Q,_,_,O,Z,dp,rp,lp,_,_,_,_,_,kp,np,qp,_,_,op,f⟩ :=
    prescribed_error_orders_data hc hC
  obtain ⟨η,ep,interior⟩ := ring_interior dp C
  obtain ⟨B,bp,grids⟩ := ring_grid_bound C (half_pos dp) Z
  obtain ⟨θ,ε,tp,hp,cov⟩ := collar_chart_cover
  obtain ⟨U,_,upper⟩ := RealGeometry.GaugeWeight.radius_upper
  let W := capMassCost (shiftFactor c C) θ U K N O B
  have wp (n) : 0 ≤ W n := le_max_of_le_left (ringMassCost_nonneg _ _ _ _ _ _)
  refine ⟨ξ,Z,d/8,min r (min 1 (min η ε)),L,θ,K,N,O,Q,W,by positivity,by positivity,lp,tp,
    kp,np,op,qp,wp,?_⟩
  intro R hr p bounds
  obtain ⟨rr,lo,ri,rc⟩ : R < r ∧ R < 1 ∧ R < η ∧ R < ε := by simpa only [lt_min_iff] using hr.2
  obtain ⟨σ,M,P,A,s,nat,_,_,sites,band,reg,shift,_,_,_,windows,_⟩ := f R ⟨hr.1,rr⟩ p bounds
  let S := ball (0:Labels) (d/8)
  have sub : S ⊆ ball (0:Labels) d := ball_subset_ball (by linarith)
  have pnorm : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    fun i => (mag_sup _).1.trans (bounds i).2
  have data (u) (hu : u ∈ ball (0:Labels) d) :
      (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p (preimageShift (R^8) p u) :=
    ⟨(reg u hu).2.2.2.1,(reg u hu).2.2.2.2.1⟩
  have small (u) (hu : u ∈ S) := band u (sub hu)
  have g : RingGridBound s S (relativeFloor c) (shiftFactor c C) B :=
    grids (φ:=preimageShift (R^8) p) isOpen_ball (convex_ball _ _) small
      (fun v hv => data v (sub hv)) (fun v hv =>
        ⟨(reg v (sub hv)).2.1.of_le (by simp),shift v (sub hv)⟩)
      (interior R ⟨hr.1,ri⟩ p pnorm s σ data)
  refine ⟨P,s,nat.mono sub,small,fun u hu => (reg u (sub hu)).2.2.2.2.2.2.2,cov R ⟨hr.1,rc⟩ sites,?_⟩
  intro z za hm wide act
  obtain ⟨ac,_,_,_,h,frame,tr,j⟩ := windows z za hm
  have al : z.a ≤ 1 := by rw [za]; exact pow_le_one₀ hr.1.le lo.le
  have jo := j.restrict sub
  have hw := h.restrict sub
  refine ⟨fun v hv => ac v (sub hv),fun v hv => tr v (sub hv),jo,
    fun v hv => frame v (sub hv),hw,?_⟩
  intro i
  obtain ⟨o,a⟩ := g.disk_orders bp np op za hm act wide tp (upper z.ha al z.y) al
    isOpen_ball (convex_ball _ _) jo hw i
  obtain ⟨co,ca,_⟩ := hw.disk_fields jo isOpen_ball i
  refine ⟨o,a,?_⟩
  intro ρ hρ
  exact ⟨o.frechet wp isOpen_ball co hρ,a.frechet wp isOpen_ball ca hρ⟩

theorem prescribed_weighted_mass {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L θ : ℝ, ∃ K N O Q W : ℕ → ℝ,
    0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 < θ ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ N n) ∧ (∀ n, 0 ≤ O n) ∧ (∀ n, 0 ≤ Q n) ∧
    (∀ n, 0 ≤ W n) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (P : BackgroundScale) (s : Labels → ModeSlice P R),
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      (∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
        z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧ z.width θ ∧ z.site.active z.M.collarAtlas) ∧
      ∀ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 → z.M.atlas = P →
        z.width θ → z.site.active z.M.collarAtlas →
        (∀ u ∈ ball (0:Labels) d, z.site.active (s u).M) ∧
        z.site.jointTriple s (ball 0 d) ∧ ModeJoint s (ball 0 d) z.site ∧
        ModeFrameOrders s (ball 0 d) z.site Q N ∧
        ComparisonWindowOrders s (ball 0 d) z.site K N O ∧
        WeightedModeMass s (ball 0 d) z W := by
  obtain ⟨_,_,d,r,L,θ,K,N,O,Q,W,dp,rp,lp,tp,k,n,o,q,w,f⟩ := prescribed_weighted_mass_data hc hC
  refine ⟨d,r,L,θ,K,N,O,Q,W,dp,rp,lp,tp,k,n,o,q,w,?_⟩
  intro R hr p band
  obtain ⟨P,s,_,h⟩ := f R hr p band
  exact ⟨P,s,h⟩

end Ricci5.Kummer.Forms.IndependentMarking
