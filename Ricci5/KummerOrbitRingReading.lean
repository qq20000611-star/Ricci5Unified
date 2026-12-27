import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitLinkNormal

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
local instance instRingReadingTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open CapScale Annular
attribute [local instance] ScaleChart.inst

variable {P : BackgroundScale} {R m D C d : ℝ} {p u : Labels} {σ : Tip → Bool}
    {z : ScaleChart m D} {i : Tip} {side : Bool}

def ringSize (D : ℝ) := 8*(1+|D|)

theorem ringSize_pos (D : ℝ) : 0 < ringSize D := by unfold ringSize; positivity

def ScaleChart.ringPoint (z : ScaleChart m D) :=
  zoom (frameCenter z.o (radiusAt z.a z.y)) (1/64) (1/64)

theorem ScaleChart.ring_geometry (z : ScaleChart m D) (cap : z.i = .cap i side)
    {x : C2} (hx : x ∈ modeBall) :
    let r := radiusAt z.a z.y
    (z.a/r,z.ringPoint x) ∈ frameRegion ∧
    zoom z.o z.r z.t x = dilate r (z.ringPoint x) ∧
    ∀ B : Two, liftTwo z.r z.t B = liftTwo 1 (r^2) B := by
  have rp := z.ha.trans_le (radius_lower z.ha z.y)
  have g : ‖z.o.1‖ ≤ 1 ∧ radiusSq z.o < (3*coreRadius/4)^2 ∧
      z.r = 1/64 ∧ z.t = 1/64 * radiusAt z.a z.y ^ 2 := by
    rcases z with ⟨M,p,σ,A,h,det,hn,a,ha,strip,y,k,inst,o,r,t,eq,rp₀,tp,dom,geom⟩
    change k = _ at cap
    subst k
    exact geom.2
  obtain ⟨ho,hs,rr,tt⟩ := g
  let q : affineDomain := ⟨z.o,hs.trans core_three_quarters⟩
  have yz : chartParam i side q = z.y := by
    rcases z with ⟨M,p,σ,A,h,det,hn,a,ha,strip,y,k,inst,o,r,t,eq,rp₀,tp,dom,geom⟩
    change k = _ at cap
    subst k
    exact ((ChartIndex.cap i side).chart_symm_param q).symm.trans eq
  let r := radiusAt z.a z.y
  have th : (1/64:ℝ) ∈ Ioc (0:ℝ) (1/64) := ⟨by norm_num,le_rfl⟩
  have e := frameRegion_mem z.ha i side q ho th
    (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx))
  rw [yz] at e
  refine ⟨e,?_,?_⟩
  · rw [rr,tt,←stretch_dilate]
    change (z.o.1 + (1/64:ℝ) • x.1,z.o.2 + (1/64*r^2) • x.2) =
      ((1:ℝ) • (z.o.1 + (1/64:ℝ) • x.1),r^2 • ((r^2)⁻¹ • z.o.2 + (1/64:ℝ) • x.2))
    have pos : 0 < r := rp
    rw [one_smul,smul_add,smul_inv_smul₀ (by positivity),←mul_smul,mul_comm (r^2)]
  · intro B
    rw [rr,tt]
    exact liftTwo_width th.1 _ _

theorem ModeSlice.ring_read (t : ModeSlice P R) (band : t.inBand m D)
    (param : t.p = relativePeriod (R^8) p u) (sign : t.σ = σ)
    (cap : z.i = .cap i side) (za : z.a = R^8)
    (far : ringSize D * z.a ≤ radiusAt z.a z.y)
    {x v w : C2} (hx : x ∈ modeBall) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let r := radiusAt z.a z.y
    let e := ringData z.a r v w (z.ringPoint x)
    e ∈ ringRegion ∧
    z.site.read t.M (t.M.comparisonField i) x ![v,w] =
      z.a^2 / r^4 * ringMode side σ i (p+u,e) := by
  intro r e
  let y := z.ringPoint x
  let n := t.M.tip i
  have ap := z.ha
  have ar := radius_lower ap z.y
  have rp : 0 < r := ap.trans_le ar
  obtain ⟨reg,eq,L⟩ := z.ring_geometry cap hx
  have lo : z.a / r ≤ 1/8 := by
    rw [div_le_iff₀ rp]
    unfold ringSize at far
    change 8*(1+|D|) * z.a ≤ r at far
    linarith only [far,mul_nonneg (abs_nonneg D) ap.le]
  have sep : 1/8 ≤ ‖y.2‖ := by
    have a : 1/4 ≤ z.a/r + ‖y.2‖ := reg.2
    linarith only [lo,a]
  have nz : y.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) sep)
  have rad : 2*(1/8:ℝ)^2 < radiusSq y := by
    exact lt_of_lt_of_le (by norm_num : 2*(1/8:ℝ)^2 < 1/8)
      (sep.trans (le_mul_of_one_le_right (norm_nonneg _)
        (le_add_of_nonneg_right (Complex.normSq_nonneg _))))
  have small : n.scale.a / r ≤ 1/8 := by
    rw [div_le_iff₀ rp]
    have hi : n.scale.a ≤ D*z.a := by rw [za]; exact (band i).2
    change 8*(1+|D|) * z.a ≤ r at far
    linarith only [hi,far,ap,mul_le_mul_of_nonneg_right (le_abs_self D) ap.le]
  refine ⟨ringRegion_mem ap ar (mem_closedBall_zero_iff.mp reg.1.2) sep hv hw,?_⟩
  have h := t.realises
  rw [param,sign] at h
  have obs := (frame_realization t.pos h).2
  have scale : n.scale.a = z.a * capRatio ((p+u) i) := by
    rw [za]; exact (t.M.ratios t.pos h i).1
  have spin : n.rotation = (frameProfile σ (p+u) i).1 :=
    congrArg Prod.fst (congrFun obs i)
  have sh : (collarMark n).scale.S = modeShell := max_eq_right (t.shell i).le
  rw [z.site.cap_comparison (t.shell i) (c:=i) (j:=side) cap hx,ite_eq_left (rfl : i = i)]
  change liftTwo z.r z.t (fixedMode (collarMark n) i side n.scale.a (zoom z.o z.r z.t x)) ![v,w] = _
  rw [eq,L,fixedMode_scale (collarMark n) (collar_admissible (t.shell i)) i side rp
    (by norm_num : (0:ℝ) < 1/8) small nz rad,sh]
  have a : (collarMark n).rotation = (frameProfile σ (p+u) i).1 := spin
  rw [a,scale]
  change (z.a * capRatio ((p+u) i))^2 / r^4 * (2/Real.pi) *
    deriv (ringAxis side σ i (p+u,e)) ((z.a * capRatio ((p+u) i) / r)^4) = _
  have tr : z.a * capRatio ((p+u) i) / r = (frameProfile σ (p+u) i).2.1 * e.1 := by
    change _ = capRatio ((p+u) i) * (z.a/r)
    ring
  rw [tr]
  unfold ringMode
  change _ = z.a^2/r^4 * (capRatio ((p+u) i)^2 * (2/Real.pi) *
    deriv (ringAxis side σ i (p+u,e)) (((frameProfile σ (p+u) i).2.1 * e.1)^4))
  ring

end Ricci5.Kummer.Forms.IndependentMarking
