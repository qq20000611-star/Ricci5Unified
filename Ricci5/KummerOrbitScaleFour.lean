import Ricci5.KummerOrbitJointSmooth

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
local instance instScaleFourTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d a : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}


def ScaleFour {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Labels × C2 → E) (u : Labels) (D : ℝ) : Prop :=
  ∀ x ∈ modeBall, ContDiffAt ℝ ∞ f (u,x) ∧
    ContDiffAt ℝ ∞ (fun y => f (u,y)) x ∧
    ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (fun y => f (u,y)) x‖ ≤ D

theorem SpatialBound.scale_four {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Labels × C2 → E} {u : Labels} {D : ℝ}
    (h : SpatialBound (fun y => f (u,y)) D)
    (sm : ∀ x ∈ modeBall, ContDiffAt ℝ ∞ f (u,x)) : ScaleFour f u D := by
  intro x hx
  exact ⟨sm x hx,(sm x hx).comp (f:=fun y => (u,y)) x
    (contDiffAt_const.prodMk contDiffAt_id), h.four ((norm_nonneg _).trans
      (h.2 0 (by decide) x hx).1) hx⟩

def FourthComparison (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (u : Labels) (F : ChartModel) (a θ B D : ℝ) : Prop :=
  (M u).ScaleCover a θ fun y i o r t =>
    let U := fun v => F v i o r t
    let V := fun v x j => (M v).localTriple (A v) (correctionOrbit T v) i o r t j x
    ScaleFour (fun z => (V z.1 - U z.1) z.2) u (B*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ)) ∧
    ScaleFour (fun z => metricGap (V z.1) (U z.1) z.2) u (D*a^(117/32:ℝ)/radiusAt a y^(5/4:ℝ))

theorem JointSmoothFamily.fourth (h : JointSmoothFamily M A T d)
    (atlas : ∀ u, (M u).atlas = P) {u : Labels} (hu : u ∈ ball (0:Labels) (d/2))
    {F : ChartModel} {θ B D : ℝ}
    (c : SmoothComparison M A u (correctionOrbit T u) F a θ B D) :
    FourthComparison M A T u F a θ B D := by
  intro y
  obtain ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,tr,met,sm⟩ := c y
  have inner : modeBall ⊆ (M u).zoomDomain i o r t :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom)
  let b : ModeSite := ⟨i,inst,o,r,t,rp,tp,fun x hx => i.chart_target ▸ (inner hx).1⟩
  have act : ∀ v ∈ closedBall (0:Labels) d, b.active (M v) := by
    intro v _
    change modeBall ⊆ (M v).zoomDomain i o r t
    unfold zoomDomain activeChart at inner ⊢
    rwa [atlas v,←atlas u]
  obtain ⟨_,vf,vg⟩ := h b act
  refine ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,?_,?_⟩
  · refine SpatialBound.scale_four tr ?_
    intro x hx
    exact (vf.contDiffAt ((spatialDomain_open _).mem_nhds (show (u,x) ∈ spatialDomain (d/2)
      from ⟨hu,hx⟩))).sub (sm x hx).2.2.1
  · refine SpatialBound.scale_four met ?_
    intro x hx
    have nh := (spatialDomain_open _).mem_nhds (show (u,x) ∈ spatialDomain (d/2) from ⟨hu,hx⟩)
    exact (contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun k =>
      (vg (oriented j) (oriented k)).contDiffAt nh).sub (sm x hx).2.2.2


open scoped Matrix.Norms.Operator

theorem scale_four_family {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r θ B W Y N : ℝ, 0 < d ∧ 0 < r ∧ 0 < θ ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (M : Labels → IndependentMarking) (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple),
      let A := fun v => normalizer (R^8) (p+v)
      JointSmoothFamily M A T (d/4) ∧
      ∀ u ∈ ball (0:Labels) (d/8),
        FourthComparison M A T u (fun v => (M v).scaledFrame) (R^8) θ Y N ∧
        FourthComparison M A T u (fun v => (M v).approximateTriple (A v)) (R^8) θ B W := by
  obtain ⟨d,r,K,L,H,θ,J,B,Z,D,W,Y,N,S,G,_,_,_,_,_,_,_,tp,_,_,_,hd,rp,_,_,fam⟩ :=
    joint_smooth_family hc hC
  refine ⟨d,r,θ,B,W,Y,N,hd,rp,tp,?_⟩
  intro R hr p band
  obtain ⟨s,M,P,T,atlas,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,smooth,_,joint,_,_⟩ :=
    fam R hr p band
  refine ⟨M,T,smooth,?_⟩
  intro u hu
  have h : u ∈ ball (0:Labels) (d/4/2) := by rwa [show d/4/2 = d/8 by ring]
  have j := joint u (ball_subset_ball (by linarith : d/8 ≤ d/2) hu)
  exact ⟨smooth.fourth atlas h j.2.2.1, smooth.fourth atlas h j.2.2.2⟩

end Ricci5.Kummer.Forms.IndependentMarking
