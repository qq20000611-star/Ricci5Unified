import Ricci5.KummerOrbitDiskEH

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
local instance instDiskPrescribedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D : ℝ}

/-- Local estimates on all compatible charts. The bound for the core applies
at every fixed rescaled radius once the scale is below the corresponding cutoff. -/
def LocalDiskOrders (s : Labels → ModeSlice P R) (S : Set Labels) (z : ScaleChart m D)
    (K N O : ℕ → ℝ) (ρ : ℝ → ℝ) : Prop :=
  (∀ θ : ℝ, 0 < θ → z.width θ → ∀ r < (1:ℝ)/4, ∀ i,
    DiskJetEstimate S r (z.site.alphaRead s i - z.site.harmonicRead s i)
      (diskErrorCost z θ O) ∧
    DiskJetEstimate S r (z.site.alphaRead s i - z.site.omega s i)
      (diskErrorCost z θ (O+N))) ∧
  (∀ k a, z.i = .cap k a → ∀ i, k ≠ i → ∀ r < (1:ℝ)/4, ∀ u ∈ S, ∀ l, ShortLabels l →
    DiskMassBound r (fun x => labelJet l (fun v => z.site.omega s i v x) u)
      (diskErrorCost z (1/64) (O+N) l.length) ∧
    DiskMassBound r (fun x => labelJet l (fun v => z.site.harmonicRead s i v x) u)
      (diskErrorCost z (1/64) O l.length)) ∧
  ∀ T : ℝ, 0 < T → z.a < ρ T → ∀ i, z.y ∈ modelZone i z.a T → DiskCoreOrders s S z i T K N O

theorem prescribed_disk_orders {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L : ℝ, ∃ K N O Q : ℕ → ℝ, ∃ ρ : ℝ → ℝ,
    0 < d ∧ 0 < r ∧ 0 ≤ L ∧ (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ N n) ∧
    (∀ n, 0 ≤ O n) ∧ (∀ n, 0 ≤ Q n) ∧ (∀ T, 0 < T → 0 < ρ T) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (P : BackgroundScale) (s : Labels → ModeSlice P R),
      (∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
        z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      ∀ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 → z.M.atlas = P →
        (∀ u ∈ ball (0:Labels) d, z.site.active (s u).M) ∧
        z.site.jointTriple s (ball 0 d) ∧ ModeJoint s (ball 0 d) z.site ∧
        ModeFrameOrders s (ball 0 d) z.site Q N ∧
        ComparisonWindowOrders s (ball 0 d) z.site K N O ∧
        LocalDiskOrders s (ball 0 d) z K N O ρ := by
  obtain ⟨d,r,L,_,_,_,_,_,K,N,Q,_,_,O,_,dp,rp,lp,_,_,_,_,_,kp,np,qp,_,_,op,f⟩ :=
    prescribed_error_orders hc hC
  choose! ρ pos small using fun T (hp : 0 < T) => core_cover_radius (relativeFloor_pos hc) hp
  refine ⟨d,min r 1,L,K,N,O,Q,ρ,dp,lt_min rp one_pos,lp,kp,np,op,qp,pos,?_⟩
  intro R hr p bounds
  obtain ⟨σ,M,P,A,s,_,_,sites,band,reg,_,_,_,_,windows,_⟩ :=
    f R ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩ p bounds
  refine ⟨P,s,sites,band,?_,?_⟩
  · intro u hu
    exact (reg u hu).2.2.2.2.2.2.2
  intro z za hm
  obtain ⟨act,_,_,_,h,frame,tr,j⟩ := windows z za hm
  have al : z.a ≤ 1 := by
    rw [za]
    exact pow_le_one₀ hr.1.le (hr.2.le.trans (min_le_right _ _))
  refine ⟨act,tr,j,frame,h,?_,?_,?_⟩
  · intro θ ht wide r hr i
    exact h.disk_errors j wide ht za isOpen_ball (convex_ball _ _) hr i
  · intro k a cap i ne r hr u hu l sh
    have e := h.other_cap j isOpen_ball (convex_ball _ _) cap ne hr hu sh
    rw [←za] at e
    exact e
  · intro T ht st i near
    obtain ⟨g,l⟩ := small T ht z.a ⟨z.ha,st⟩
    exact h.core_orders j isOpen_ball (convex_ball _ _) np za al hm band g l near

end Ricci5.Kummer.Forms.IndependentMarking
