import Ricci5.KummerRoundOverlap

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A single smooth pullback up to both poles, using the south chart at and beyond pi. -/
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

def smoothPull (a : ℝ) (b : Tip) (w : RealCovector) : One Space4 ℝ := fun x =>
  if x 1 < Real.pi then pullOne (eulerPoint a) (covChart w (.cap b false)) x
  else pullOne (southEuler a) (covChart w (.cap b true)) x

def smoothLink (a r : ℝ) (b : Tip) (w : RealCovector) : Link.Form :=
  sliceForm (smoothPull a b w) r

theorem north_data (P : BackgroundScale) {x : Space4}
    (hr : x 0 ∈ radiiCell P.a P.S) (ht : x 1 ∈ Ico (0:ℝ) Real.pi) :
    ContDiffAt ℝ ∞ (eulerPoint P.a) x ∧ eulerPoint P.a x ∈ affineDomain := by
  rcases ht.1.eq_or_lt with h0|h0
  · have hp := disc_pos P.ha hr.1
    have hn := (sub_pos.mpr (pow_lt_pow_left₀ hr.1 P.ha.le (by decide : (4:ℕ) ≠ 0))).ne'
    have hd : ContDiffAt ℝ ∞ (fun y : Space4 => discRoot P.a (y 0)) x :=
      (show ContDiffAt ℝ ∞ (fun y : Space4 => (y 0)^4-P.a^4) x by fun_prop).sqrt hn
    have hc : Real.cos (x 1/2) ≠ 0 := by simp [←h0]
    have ht' : ContDiffAt ℝ ∞ (fun y : Space4 => Real.tan (y 1/2)) x := by
      simp_rw [Real.tan_eq_sin_div_cos]
      exact (show ContDiffAt ℝ ∞ (fun y : Space4 => Real.sin (y 1/2)) x by fun_prop).div
        (by fun_prop) hc
    have ofr : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have cp : ContDiff ℝ ∞ EHBolt.phase := (ofr.mul contDiff_const).cexp
    constructor
    · exact ((ofr.contDiffAt.comp x ht').mul
        (cp.contDiffAt.comp x (show ContDiffAt ℝ ∞ (fun y : Space4 => -y 2) x by fun_prop))).prodMk
        ((ofr.contDiffAt.comp x (hd.mul
          (show ContDiffAt ℝ ∞ (fun y : Space4 => Real.cos (y 1/2)^2) x by fun_prop))).mul
          (cp.contDiffAt.comp x (show ContDiffAt ℝ ∞ (fun y : Space4 => y 3+y 2) x by fun_prop)))
    · have le : discRoot P.a (x 0) < P.S := (Real.sqrt_lt (sub_nonneg.mpr (pow_le_pow_left₀ P.ha.le hr.1.le 4)) P.hS.le).mpr hr.2
      change radiusSq (eulerPoint P.a x) < coreRadius^2
      simpa [radiusSq,CapMetric.weight,eulerPoint,←h0,phase_norm_one,abs_of_pos hp] using
        le.trans (patch_height P)
  · have hx : x ∈ EguchiHanson.chart P.a := ⟨hr.1,h0,ht.2⟩
    exact ⟨euler_smooth P.ha hx,euler_inside P hx hr.2⟩

theorem south_germ (P : BackgroundScale) (b : Tip) (w : RealCovector) {x : Space4}
    (hr : x 0 ∈ radiiCell P.a P.S) (ht : 0 < x 1) :
    smoothPull P.a b w =ᶠ[𝓝 x] pullOne (southEuler P.a) (covChart w (.cap b true)) := by
  have o : IsOpen (radiiCell P.a P.S) :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt ((continuous_id.pow 4).sub continuous_const) continuous_const)
  filter_upwards [(continuous_apply (0:Fin 4)).continuousAt.eventually (o.eventually_mem hr),
    continuousAt_const.eventually_lt (continuous_apply (1:Fin 4)).continuousAt ht] with y hy hp
  rw [smoothPull]
  split
  · rename_i hl
    exact (two_pulls P b w ⟨hy.1,hp,hl⟩ hy.2).symm
  · rfl

theorem north_germ (a : ℝ) (b : Tip) (w : RealCovector) {x : Space4} (ht : x 1 < Real.pi) :
    smoothPull a b w =ᶠ[𝓝 x] pullOne (eulerPoint a) (covChart w (.cap b false)) := by
  filter_upwards [(continuous_apply (1:Fin 4)).continuousAt.eventually_lt continuousAt_const ht]
    with y hy
  exact ite_eq_left hy

theorem smoothPull_at (P : BackgroundScale) (b : Tip) {w : RealCovector} (hw : SmoothCovector w)
    {x : Space4} (hr : x 0 ∈ radiiCell P.a P.S) (ht : x 1 ∈ Link.polar) :
    ContDiffAt ℝ ∞ (smoothPull P.a b w) x := by
  rcases ht.2.eq_or_lt with e|e
  · obtain ⟨hd,hi⟩ := north_data P (x:=reverseEuler x) hr
      (show Real.pi - x 1 ∈ Ico (0:ℝ) Real.pi by simp [e,Real.pi_pos])
    have c : ContDiffAt ℝ ∞ (covChart w (.cap b true)) (southEuler P.a x) :=
      hw ((ChartIndex.cap b true).atParam ⟨_,hi⟩)
    exact (pullOne_smoothAt (hd.comp x reverse_smooth.contDiffAt) c).congr_of_eventuallyEq
      (south_germ P b w hr (e.symm ▸ Real.pi_pos))
  · obtain ⟨hd,hi⟩ := north_data P hr ⟨ht.1,e⟩
    have c : ContDiffAt ℝ ∞ (covChart w (.cap b false)) (eulerPoint P.a x) :=
      hw ((ChartIndex.cap b false).atParam ⟨_,hi⟩)
    exact (pullOne_smoothAt hd c).congr_of_eventuallyEq (north_germ P.a b w e)

theorem smoothLink_eq (a r : ℝ) (b : Tip) (w : RealCovector)
    {z : Link.Angle} (hz : z.1 < Real.pi) :
    let u := linkPull a r (.cap b false) w
    let v := smoothLink a r b w
    (∀ i, u i z = v i z) ∧ (∀ i, Link.exterior u i z = Link.exterior v i z) := by
  intro u v
  have eq (i) : u i =ᶠ[𝓝 z] v i := by
    filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hz] with y hy
    exact congrArg (fun L : Space4 →L[ℝ] ℝ => L (EHBolt.axis i.succ))
      (north_germ a b w (x:=coords r y) hy).self_of_nhds.symm
  have ex (i) : Link.dx (u i) z = Link.dx (v i) z :=
    ((eq i).comp_tendsto (show Tendsto (fun t => (t,z.2)) (𝓝 z.1) (𝓝 z) from
      tendsto_id.prodMk_nhds tendsto_const_nhds)).deriv_eq
  have ey (i) : Link.dy (u i) z = Link.dy (v i) z :=
    ((eq i).comp_tendsto (show Tendsto (fun t => (z.1,t,z.2.2)) (𝓝 z.2.1) (𝓝 z) from
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))).deriv_eq
  have ez (i) : Link.dz (u i) z = Link.dz (v i) z :=
    ((eq i).comp_tendsto (show Tendsto (fun t => (z.1,z.2.1,t)) (𝓝 z.2.2) (𝓝 z) from
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id))).deriv_eq
  refine ⟨fun i => (eq i).self_of_nhds,?_⟩
  intro i
  fin_cases i <;> simp [Link.exterior,ex,ey,ez]

end Ricci5.Kummer.Forms.IndependentMarking
