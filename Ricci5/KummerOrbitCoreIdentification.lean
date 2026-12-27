import Ricci5.KummerOrbitTensorTail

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
local instance instCoreIdentificationTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {d D : ℝ}

def ScaleChart.FramedModel (z : ScaleChart d D) (b : Tip) : Prop :=
  let m := z.M.tip b
  ∀ x ∈ modeBall, ∃ (i : Bool) (f : C2 → C2),
    let q := zoom z.o z.r z.t x
    (fderiv ℝ f q).toLinearMap.det = 1 ∧ radiusSq (f q) = radiusSq q ∧
    ∀ᶠ y in 𝓝 x,
      let p := zoom z.o z.r z.t y
      let T := (fderiv ℝ f p).comp (stretchMap z.r z.t)
      ContDiffAt ℝ ∞ f p ∧
      (∀ k v w, z.bare y k ![v,w] = (z.r*z.t)⁻¹ *
        ehTripleValue m.scale.a i (star m.rotation * component k * m.rotation) (f p) (T v) (T w)) ∧
      ∀ v w, z.coreForm b y ![v,w] = (z.r*z.t)⁻¹ * ehNormalValue m.scale.a (f p) (T v) (T w)

theorem ScaleChart.InCore.framed {z : ScaleChart d D} {b : Tip} {s : Bool}
    (inner : z.InCore b s) : z.FramedModel b := by
  intro x hx
  let m := z.M.tip b
  let n := collarMark m
  let g := zoom z.o z.r z.t
  have h : AxisRange n m.scale.a := collar_admissible inner.2.1
  obtain ⟨i,f,det,hr,ev⟩ := fixedCap_transport n b s (g x)
  refine ⟨i,f,det,hr,?_⟩
  have cont : ContinuousAt g x := (zoom_smooth _ _ _).continuous.continuousAt
  have near : ∀ᶠ y in 𝓝 x, radiusSq (f (g y)) < m.scale.S :=
    ((radiusSq_continuous.continuousAt.comp ev.self_of_nhds.1.continuousAt).comp cont).eventually
      (gt_mem_nhds (hr.trans_lt (inner.2.2 x hx)))
  filter_upwards [cont.eventually ev,near] with y e hy
  obtain ⟨sm,eq⟩ := e
  let p := g y
  let T := (fderiv ℝ f p).comp (stretchMap z.r z.t)
  refine ⟨sm,?_,?_⟩
  · intro k v w
    rw [bare,scaledFrame,liftTwo_eval,inner.1]
    congr 1
    let E := star m.rotation * component k * m.rotation
    change bundled (fixedCap n m.scale b s E) p ![stretchMap z.r z.t v,stretchMap z.r z.t w] = _
    rw [bundled_apply (fixedCap_exact _ _ _ _ _ _),show fixedCap n m.scale b s E p _ _ = _
      from eq m.scale E _ _,reference_linear,axisSlope,capQ,capD]
    have iq := Radial.inner_model m.scale.a m.scale.hS hy
    rw [iq.1,iq.2]
    rfl
  intro v w
  have hv : radiusSq (f p) < n.scale.S := hy.trans_le (le_max_left _ _)
  rw [coreForm,zoomTest,liftTwo_eval,inner.1]
  congr 1
  simp only [comparisonTest,fixedTest,ite_true]
  change fixedMode n b s m.scale.a p ![stretchMap z.r z.t v,stretchMap z.r z.t w] = _
  rw [fixedMode_pull (D:=fderiv ℝ f p) (y:=f p) (i:=i) h eq]
  change axisMode n b i (m.scale.a,f p) (fderiv ℝ f p ∘ ![stretchMap z.r z.t v,stretchMap z.r z.t w]) =
    ehNormalValue m.scale.a (f p) (T v) (T w)
  rw [←axisMode_inner_value h b i (f p) hv]
  congr 1
  funext j;fin_cases j <;> rfl


theorem ScaleChart.InCore.width_bounds {z : ScaleChart d D} {b : Tip} {j : Bool} {N : ℝ}
    (inner : z.InCore b j) (near : z.y ∈ modelZone b z.a N) :
    z.r = 1/64 ∧ z.a^2/64 ≤ z.t ∧ z.t ≤ (1+N^2)*z.a^2/64 := by
  obtain ⟨k,p,e,hp⟩ := near
  have lo := pow_le_pow_left₀ z.ha.le (radius_lower z.ha z.y) 2
  have hi := (cap_radius_bounds z.ha b k p).2.2
  rw [e] at hi
  have hit := inner.1
  rcases z with ⟨M,P,σ,A,hm,det,hn,a,ha,strip,y,i,inst,o,l,t,eq,rp,tp,dom,geom⟩
  change i = _ at hit
  subst i
  obtain ⟨_,_,_,rr,tt⟩ := geom
  change l = 1/64 ∧ a^2/64 ≤ t ∧ t ≤ (1+N^2)*a^2/64
  change a^2 ≤ radiusAt a y ^ 2 at lo
  change radiusAt a y ^ 2 ≤ a^2 + radiusSq p.val at hi
  change radiusSq p.val ≤ (N*a)^2 at hp
  rw [rr,tt]
  exact ⟨rfl,by linarith only [lo],by linarith only [hi,hp]⟩

theorem core_rescaled_orders (hd : 0 < d) {N : ℝ} (hn : 0 < N) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a ∈ Ioo (0:ℝ) ρ,
      ∀ {M : IndependentMarking} {A : Mat} {seq : OrbitSeq} {Q : Tip → GlobalModeForm}
        {D : ℝ} {W : ℕ → ℝ}, M.CoreCover A seq Q a d D W →
      ∀ b y, y ∈ modelZone b a N →
        ∃ z : ScaleChart d D, z.M = M ∧ z.A = A ∧ z.a = a ∧ z.y = y ∧
          z.r = 1/64 ∧ a^2/64 ≤ z.t ∧ z.t ≤ (1+N^2)*a^2/64 ∧ z.FramedModel b ∧
          ∀ k, z.CoreBound b (Q b) seq k (W k) := by
  obtain ⟨ρ,rp,small⟩ := core_cover_radius hd hn
  refine ⟨ρ,rp,?_⟩
  intro a ha M A seq Q D W cov b y near
  obtain ⟨l,h⟩ := small a ha
  obtain ⟨z,j,m,w,e,f,inner,bd⟩ := cov N hn l h b y near
  have bnd := inner.width_bounds (N:=N) (by rw [e,f];exact near)
  rw [e] at bnd
  exact ⟨z,m,w,e,f,bnd.1,bnd.2.1,bnd.2.2,inner.framed,bd⟩

end Ricci5.Kummer.Forms.IndependentMarking
