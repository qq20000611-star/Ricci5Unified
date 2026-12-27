import Ricci5.KummerOrbitDiskGridMass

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
local instance instDiskModeMassTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D θ r : ℝ}
    {s : Labels → ModeSlice P R} {S : Set Labels} {b : ModeSite}
    {K N O : ℕ → ℝ} {z : ScaleChart m D} {u : Labels}

def ModeSite.alphaRead (b : ModeSite) (s : Labels → ModeSlice P R) (i : Tip)
    (v : Labels) := b.read (s v).M ((s v).M.comparisonField i)

def ModeSite.harmonicRead (b : ModeSite) (s : Labels → ModeSlice P R) (i : Tip)
    (v : Labels) := b.read (s v).M ((s v).harmonic i)

/-- A local continuous representative and the quantitative parameter estimate
for the corresponding map into the window L² space. -/
def WindowJetEstimate (b : ModeSite) (S : Set Labels) (F : Labels → C2 → Two)
    (K : ℕ → ℝ) : Prop :=
  ∃ X : Labels → b.formsL2, ContDiffOn ℝ ∞ X S ∧ ∀ v ∈ S,
    (∀ᵐ y ∂b.windowMeasure, X v y = F v (b.coord y)) ∧
    ContinuousOn (F v) (ball 0 (1/4)) ∧ ∀ n, ‖iteratedFDeriv ℝ n X v‖ ≤ K n

theorem ModeJoint.slices (h : ModeJoint s S b) (op : IsOpen S) (i : Tip) :
    (∀ x ∈ ball (0:C2) (1/4), ContDiffOn ℝ ∞ (fun v => b.omega s i v x) S) ∧
    (∀ x ∈ ball (0:C2) (1/4), ContDiffOn ℝ ∞ (fun v => b.harmonicRead s i v x) S) ∧
    (∀ v ∈ S, ContinuousOn (b.omega s i v) (ball 0 (1/4))) ∧
    (∀ v ∈ S, ContinuousOn (b.harmonicRead s i v) (ball 0 (1/4))) := by
  obtain ⟨ha,om,_⟩ := h i
  have o := op.prod (isOpen_ball (x:=(0:C2)) (ε:=(1:ℝ)/4))
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx v hv
    exact ((om.contDiffAt (o.mem_nhds (show (v,x) ∈ _ from ⟨hv,hx⟩))).comp
      (f:=fun w => (w,x)) v (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  · intro x hx v hv
    exact ((ha.contDiffAt (o.mem_nhds (show (v,x) ∈ _ from ⟨hv,hx⟩))).comp
      (f:=fun w => (w,x)) v (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  · intro v hv
    exact om.continuousOn.comp (f:=fun x => (v,x)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨hv,hx⟩)
  · intro v hv
    exact ha.continuousOn.comp (f:=fun x => (v,x)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨hv,hx⟩)

theorem ComparisonWindowOrders.disk_fields (h : ComparisonWindowOrders s S b K N O)
    (j : ModeJoint s S b) (op : IsOpen S) (i : Tip) :
    WindowJetEstimate b S (b.omega s i) (fun n => K n + (R^8)^2 * N n) ∧
    WindowJetEstimate b S (b.harmonicRead s i) K ∧
    WindowJetEstimate b S (b.alphaRead s i - b.omega s i) (fun n => (R^8)^2 * (O n + N n)) ∧
    WindowJetEstimate b S (b.alphaRead s i - b.harmonicRead s i) (fun n => (R^8)^2 * O n) := by
  obtain ⟨A,X,Y,ca,cx,cy,bd⟩ := h i
  obtain ⟨_,_,om,ha⟩ := j.slices op i
  have c (v) : ContinuousOn (b.alphaRead s i v) (ball 0 (1/4)) :=
    ((b.read_regular (comparison_probe ((s v).shell i)).1).congr
      (b.comparison_read (s v).M i)).mono (ball_subset_closedBall.trans modeDisk_sub)
  refine ⟨⟨Y,cy,?_⟩,⟨X,cx,?_⟩,⟨A-Y,ca.sub cy,?_⟩,⟨A-X,ca.sub cx,?_⟩⟩
  · intro v hv
    obtain ⟨_,_,sy,k⟩ := bd v hv
    exact ⟨sy,om v hv,fun n => (k n).2.1⟩
  · intro v hv
    obtain ⟨_,sx,_,k⟩ := bd v hv
    exact ⟨sx,ha v hv,fun n => (k n).1⟩
  · intro v hv
    obtain ⟨sa,_,sy,k⟩ := bd v hv
    refine ⟨?_,(c v).sub (om v hv),fun n => (k n).2.2.2.2⟩
    filter_upwards [sa,sy,Lp.coeFn_sub (A v) (Y v)] with y a d e
    exact e.trans (congrArg₂ (· - ·) a d)
  · intro v hv
    obtain ⟨sa,sx,_,k⟩ := bd v hv
    refine ⟨?_,(c v).sub (ha v hv),fun n => (k n).2.2.2.1⟩
    filter_upwards [sa,sx,Lp.coeFn_sub (A v) (X v)] with y a d e
    exact e.trans (congrArg₂ (· - ·) a d)


variable {F G : Labels → C2 → Two}

theorem WindowJetEstimate.delta (h : WindowJetEstimate z.site S F K)
    (wide : z.width θ) (ht : 0 < θ) (op : IsOpen S) (cv : Convex ℝ S)
    (hr : r < 1/4) {t : List ModeIncrement} (grid : ModeGrid S t u) :
    DiskMassBound r (fun x => modeDelta t (fun v => F v x) u)
      (2 / θ^4 * (K t.length / radiusAt z.a z.y ^ 2)^2) := by
  obtain ⟨X,sm,bd⟩ := h
  exact ScaleChart.disk_delta_bound wide ht op cv hr sm (fun v hv => (bd v hv).1)
    (fun v hv => (bd v hv).2.1.mono (closedBall_subset_ball hr)) grid
    (fun v hv => (bd v hv).2.2 _)

theorem WindowJetEstimate.jet (h : WindowJetEstimate z.site S F K)
    (wide : z.width θ) (ht : 0 < θ) (op : IsOpen S) (cv : Convex ℝ S)
    (sm : ∀ x ∈ ball (0:C2) (1/4), ContDiffOn ℝ ∞ (fun v => F v x) S)
    (hr : r < 1/4) (hu : u ∈ S) {l : List Labels} (sh : ShortLabels l) :
    DiskMassBound r (fun x => labelJet l (fun v => F v x) u)
      (2 / θ^4 * (K l.length / radiusAt z.a z.y ^ 2)^2) := by
  apply disk_jet_mass op (fun x hx => sm x (closedBall_subset_ball hr hx)) hu sh
  intro t grid len
  rw [←len]
  exact h.delta wide ht op cv hr grid

theorem WindowJetEstimate.vanishing (h : WindowJetEstimate b S (G-F) K)
    (zero : ∀ v ∈ S, ∀ x ∈ ball (0:C2) (1/4), G v x = 0)
    (cont : ∀ v ∈ S, ContinuousOn (F v) (ball 0 (1/4))) :
    WindowJetEstimate b S F K := by
  obtain ⟨X,sm,bd⟩ := h
  refine ⟨-X,sm.neg,?_⟩
  intro v hv
  obtain ⟨rep,_,bound⟩ := bd v hv
  refine ⟨?_,cont v hv,?_⟩
  · filter_upwards [rep,Lp.coeFn_neg (X v),ae_restrict_mem b.open_window.measurableSet]
      with y hy e m
    simp only [Pi.neg_apply,e,hy,Pi.sub_apply,zero v hv _ m.2,zero_sub,neg_neg]
  · intro n
    rw [iteratedFDeriv_neg_apply,norm_neg]
    exact bound n

theorem ComparisonWindowOrders.other_cap (h : ComparisonWindowOrders s S z.site K N O)
    (j : ModeJoint s S z.site) (op : IsOpen S) (cv : Convex ℝ S)
    {i k : Tip} {a : Bool} (cap : z.i = .cap k a) (ne : k ≠ i)
    (hr : r < 1/4) (hu : u ∈ S) {l : List Labels} (sh : ShortLabels l) :
    DiskMassBound r (fun x => labelJet l (fun v => z.site.omega s i v x) u)
      (2 / (1/64:ℝ)^4 * ((R^8)^2 * (O l.length + N l.length) / radiusAt z.a z.y ^ 2)^2) ∧
    DiskMassBound r (fun x => labelJet l (fun v => z.site.harmonicRead s i v x) u)
      (2 / (1/64:ℝ)^4 * ((R^8)^2 * O l.length / radiusAt z.a z.y ^ 2)^2) := by
  have zero (v) (_ : v ∈ S) (x) (hx : x ∈ ball (0:C2) (1/4)) :
      z.site.alphaRead s i v x = 0 := by
    rw [ModeSite.alphaRead,z.site.cap_comparison ((s v).shell i) (c:=k) (j:=a) cap
      (modeDisk_sub (ball_subset_closedBall hx)),ite_eq_right ne]
  obtain ⟨_,_,e,f⟩ := h.disk_fields j op i
  obtain ⟨so,sa,co,ca⟩ := j.slices op i
  exact ⟨(e.vanishing zero co).jet (z.cap_width cap) (by norm_num) op cv so hr hu sh,
    (f.vanishing zero ca).jet (z.cap_width cap) (by norm_num) op cv sa hr hu sh⟩

end Ricci5.Kummer.Forms.IndependentMarking
