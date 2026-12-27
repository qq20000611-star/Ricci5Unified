import Ricci5.KummerOrbitCommonFrameGrid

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
local instance instControlledModesTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

structure ModeConstants (c C : ℝ) where
  d : ℝ
  L : ℝ
  θ : ℝ
  Q : ℕ → ℝ
  N : ℕ → ℝ
  W : ℕ → ℝ
  K : ℕ → ℝ
  O : ℕ → ℝ
  H : ℕ → ℕ → ℝ
  D : ℕ → ℕ → ℝ
  e : ScaleParameters
  Z : ℕ → ℝ
  dp : 0 < d
  lp : 0 ≤ L
  tp : 0 < θ
  wp : ∀ n, 0 ≤ W n
  kp : ∀ n, 0 ≤ K n
  np : ∀ n, 0 ≤ N n
  op : ∀ n, 0 ≤ O n

variable {c C R : ℝ} {P : BackgroundScale}

def ModeConstants.ball (a : ModeConstants c C) := Metric.ball (0:Labels) a.d

structure ControlledSite (a : ModeConstants c C) (s : Labels → ModeSlice P R)
    (z : ScaleChart (relativeFloor c) (shiftFactor c C)) : Prop where
  active : ∀ u ∈ a.ball, z.site.active (s u).M
  joint : z.site.jointTriple s a.ball
  reg : ModeJoint s a.ball z.site
  frame : ModeFrameOrders s a.ball z.site a.Q a.N
  comparison : ComparisonWindowOrders s a.ball z.site a.K a.N a.O
  mass : WeightedModeMass s a.ball z a.W
  jets : ChartJetControl a.ball (z.site.familyFrame s) a.H
  correction : ChartJetControl a.ball (fun u => z.weight⁻¹ • z.site.correction (s u).seq) a.D

structure ControlledModes (a : ModeConstants c C) (p : Labels) (s : Labels → ModeSlice P R) : Prop where
  marked : MarkedScaleData a.e c a.Z p s a.ball
  band : ∀ u ∈ a.ball, (s u).inBand (relativeFloor c) (shiftFactor c C)
  period : ∀ u ∈ a.ball, (s u).AtPeriod (relativePeriod (R^8) p u) a.L
  cover : ∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
    z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧ z.width a.θ ∧ z.site.active z.M.collarAtlas
  estimates : ∀ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 → z.M.atlas = P →
    z.width a.θ → z.site.active z.M.collarAtlas → ControlledSite a s z

def ModeConstants.realized (a : ModeConstants c C) (r : ℝ) : Prop :=
  ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (P : BackgroundScale) (s : Labels → ModeSlice P R), ControlledModes a p s

theorem controlled_mode_family (hc : 0 < c) (hC : 0 < C) :
    ∃ a : ModeConstants c C, ∃ r : ℝ, 0 < r ∧ a.realized r := by
  obtain ⟨e,Z,d,r,L,θ,K,N,O,Q,W,dp,rp,lp,tp,kp,np,op,_,wp,f⟩ :=
    prescribed_weighted_mass_data hc hC
  obtain ⟨ε,G,D,ep,_,pos,bd⟩ := common_frame_caps hc hC tp e
  let a : ModeConstants c C := ⟨d,L,θ,Q,N,W,K,O,frameJetCost Z G D,
    fun k n => frechetCompCost Z (fun i => D i n) k,e,Z,dp,lp,tp,wp,kp,np,op⟩
  refine ⟨a,min r ε,lt_min rp ep,?_⟩
  intro R hr p band
  obtain ⟨rr,re⟩ := lt_min_iff.mp hr.2
  obtain ⟨P,s,nat,inside,per,cover,all⟩ := f R ⟨hr.1,rr⟩ p band
  have sites : ScaleSites c C R θ P := by
    intro y
    obtain ⟨z,za,hm,zy,w,_⟩ := cover y
    exact ⟨z,za,hm,zy,w⟩
  refine ⟨P,s,nat,inside,per,cover,?_⟩
  intro z za hm wide act
  obtain ⟨ac,jt,j,fr,cmp,mass⟩ := all z za hm wide act
  obtain ⟨jets,corr⟩ := nat.frame_control (G:=G) isOpen_ball hm pos
    (fun h => bd R ⟨hr.1,re⟩ p band h sites z za hm wide)
  exact ⟨ac,jt,j,fr,cmp,mass,jets,corr⟩

/-- The index ranges simultaneously over scales, markings, spatial charts and all tips. -/
structure ModeChart (a : ModeConstants c C) where
  P : BackgroundScale
  R : ℝ
  s : Labels → ModeSlice P R
  z : ScaleChart (relativeFloor c) (shiftFactor c C)
  b : Tip
  ctrl : ControlledSite a s z

variable {a : ModeConstants c C}

def ModeChart.weight (i : ModeChart a) := normalWeight i.z i.b
def ModeChart.omega (i : ModeChart a) (u : Labels) :=
  i.z.site.omega i.s i.b u ∘ modeContraction

theorem ModeConstants.omega_bounds (a : ModeConstants c C) (n k : ℕ) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    MixedInteriorBounds (fun _ : ModeChart a => a.ball) ModeChart.weight ModeChart.omega n k r := by
  exact omega_mixed_interior (s:=ModeChart.s) (z:=ModeChart.z) a.wp
    (fun i => i.ctrl.active) (fun i => i.ctrl.joint) (fun i => i.ctrl.reg)
    (fun i => i.ctrl.frame) (fun i => i.ctrl.mass)
    (fun j => chart_grid_jets isOpen_ball (convex_ball _ _) (fun g => g.idx.ctrl.jets) j)
    ModeChart.b hr k

theorem prescribed_omega_mixed (hc : 0 < c) (hC : 0 < C) :
    ∃ a : ModeConstants c C, ∃ ε : ℝ, 0 < ε ∧ a.realized ε ∧
      ∀ n k, ∀ r ∈ Ioo (0:ℝ) (1/2),
        MixedInteriorBounds (fun _ : ModeChart a => a.ball) ModeChart.weight ModeChart.omega n k r := by
  obtain ⟨a,ε,ep,h⟩ := controlled_mode_family hc hC
  exact ⟨a,ε,ep,h,fun n k _ hr => a.omega_bounds n k hr⟩

end Ricci5.Kummer.Forms.IndependentMarking
