import Ricci5.KummerRoundBoundary

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The smooth representative satisfies the actual periodic and polar boundary conditions. -/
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


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

theorem smoothLink_regular (P : BackgroundScale) (b : Tip) {w : RealCovector}
    (hw : SmoothCovector w) {r : ℝ} (hr : r ∈ radiiCell P.a P.S) :
    Link.Regular (smoothLink P.a r b w) := by
  let α := smoothPull P.a b w
  let u := smoothLink P.a r b w
  have smooth (z : Link.Angle) (hz : z ∈ Link.box) : ContDiffAt ℝ ∞ α (coords r z) :=
    smoothPull_at P b hw hr hz.1
  have diff (z : Link.Angle) (hz : z ∈ Link.box) :=
    (smooth z hz).differentiableAt (by simp)
  have dc : ContDiff ℝ ∞ (coords r) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [coords] <;> fun_prop
  have du (i : Fin 3) (z : Link.Angle) (hz : z ∈ Link.box) : DifferentiableAt ℝ (u i) z :=
    ((diff z hz).comp z (dc.differentiable (by simp) z)).clm_apply (differentiableAt_const _)
  have cd (i j : Fin 4) : ContinuousOn (fun z => fderiv ℝ α (coords r z)
      (EHBolt.axis i) (EHBolt.axis j)) Link.box := by
    intro z hz
    exact ((((smooth z hz).continuousAt_fderiv (by simp)).comp dc.continuous.continuousAt).clm_apply
      continuousAt_const |>.clm_apply continuousAt_const).continuousWithinAt
  refine ⟨fun i z hz => (du i z hz).continuousAt.continuousWithinAt,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (cd 1 i.succ).congr (fun z hz => slice_dx (diff z hz) i)
  · exact fun i => (cd 2 i.succ).congr (fun z hz => slice_dy (diff z hz) i)
  · exact fun i => (cd 3 i.succ).congr (fun z hz => slice_dz (diff z hz) i)
  · intro i z hz
    exact ((du i z hz).comp z.1
      (show DifferentiableAt ℝ (fun t : ℝ => (t,z.2)) z.1 by fun_prop)).hasDerivAt
  · intro i z hz
    exact ((du i z hz).comp z.2.1
      (show DifferentiableAt ℝ (fun t : ℝ => (z.1,t,z.2.2)) z.2.1 by fun_prop)).hasDerivAt
  · intro i z hz
    exact ((du i z hz).comp z.2.2
      (show DifferentiableAt ℝ (fun t : ℝ => (z.1,z.2.1,t)) z.2.2 by fun_prop)).hasDerivAt
  · intro i t _ q _
    have e : coords r (t,2*Real.pi,q) = coords r (t,0,q) + angularShift 1 0 := by
      funext k; fin_cases k <;> simp [coords,angularShift]
    unfold smoothLink sliceForm
    rw [e,smoothPull_shift]
  · intro i t _ p _
    have e : coords r (t,p,2*Real.pi) = coords r (t,p,0) + angularShift 0 1 := by
      funext k; fin_cases k <;> simp [coords,angularShift]
    unfold smoothLink sliceForm
    rw [e,smoothPull_shift]
  · intro p _ q _ t ht
    have e := collapsed_pole P b w (x:=coords r (t,p,q)) hr ht
    rw [collapsedAxis,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at e
    exact e

theorem roundLink_smooth_iff (a r : ℝ) (b : Tip) (w : RealCovector) :
    roundLink (linkPull a r (.cap b false) w) ↔ roundLink (smoothLink a r b w) := by
  let u := linkPull a r (.cap b false) w
  let v := smoothLink a r b w
  have hw : Link.integral (Link.Mode.wedge u) = Link.integral (Link.Mode.wedge v) := by
    apply integral_congr_ae
    filter_upwards [ae_regular_angle] with z hz
    obtain ⟨h,e⟩ := smoothLink_eq a r b w (z:=z) hz.2
    simp only [u,v,Link.Mode.wedge,Link.dot,h,e]
  have he : Link.integral (Link.Mode.density u) = Link.integral (Link.Mode.density v) := by
    apply integral_congr_ae
    filter_upwards [ae_regular_angle] with z hz
    simp only [u,v,Link.Mode.density,(smoothLink_eq a r b w (z:=z) hz.2).2]
  change roundLink u ↔ roundLink v
  unfold roundLink
  rw [hw,he]

end Ricci5.Kummer.Forms.IndependentMarking
