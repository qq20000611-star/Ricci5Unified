import Ricci5.KummerRelativeTriple
import Ricci5.KummerGeometricWedge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The cohomological Gram matrix for sixteen independently marked caps.
We integrate the actual wedge density with respect to the unit-mass flat measure. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open private singleDefect single_measurable single_integrable integral_single cover cover_preserves
  from Ricci5.KummerGlobalVolume

open Classical in
def localDefect (P : BackgroundScale) (b : Tip) (y : Resolved) : ℝ :=
  if y ∈ closedCore P.S b then Radial.density P.a P.S (denominator b (blowdown y))-1 else 0

theorem local_integral (P : BackgroundScale) (b : Tip) :
    Integrable (localDefect P b) flatMeasure ∧
    (∫ y, localDefect P b y ∂flatMeasure) = -(Real.pi^2*P.a^4)/2 := by
  have ms : MeasurableSet (closedCore P.S b) :=
    (measurableSet_le ((measurable_radius b).comp measurable_blowdown) measurable_const).inter
      (measurableSet_le ((measurable_denominator b).comp measurable_blowdown) measurable_const)
  have md : Measurable (localDefect P b) := by
    unfold localDefect
    exact Measurable.ite ms (((RadialHodge.density_smooth _ P.hS).continuous.measurable.comp
      ((measurable_denominator b).comp measurable_blowdown)).sub measurable_const) measurable_const
  have tr : MeasurePreserving (fun t : Torus => halfPeriod b+t) volume volume :=
    measurePreserving_add_left _ _
  have e : (localDefect P b) ∘ cover = fun t => singleDefect P (halfPeriod b+t) := by
    funext t
    have hc : cover t ∈ closedCore P.S b ↔ ‖halfPeriod b+t‖≤gateRadius/2 ∧
        denomAt (halfPeriod b+t)≤2*P.S := Iff.rfl
    have hd : denominator b (blowdown (cover t))=denomAt (halfPeriod b+t) := rfl
    simp only [comp_apply,localDefect,hc,hd,singleDefect]
  have hm := md.aestronglyMeasurable (μ:=flatMeasure)
  constructor
  · rw [← cover_preserves.map_eq] at hm ⊢
    rw [integrable_map_measure hm cover_preserves.measurable.aemeasurable, e]
    exact tr.integrable_comp_of_integrable (single_integrable P)
  · have a := integral_map cover_preserves.measurable.aemeasurable
      (show AEStronglyMeasurable (localDefect P b) (Measure.map cover volume) by
        rwa [cover_preserves.map_eq])
    have t := integral_map tr.measurable.aemeasurable
      ((single_measurable P).aestronglyMeasurable (μ:=Measure.map (fun t : Torus => halfPeriod b+t) volume))
    rw [cover_preserves.map_eq] at a
    rw [tr.map_eq] at t
    exact a.trans ((congrArg (fun f : Torus → ℝ => ∫ x, f x) e).trans (t.symm.trans (integral_single P)))

def wedgeInFrame (M : IndependentMarking) {y : Resolved} (F : SurfaceFrame y) :=
  geometricInFrame (M.tip (index F.index)) F

def wedgeDensity (M : IndependentMarking) (y : Resolved) := M.wedgeInFrame (M.atlas.frame y)

def intersection (p : Tip → Period) : TripleMatrix :=
  fun i j => (1 : TripleMatrix) i j - (∑ b, p b i * p b j)/2

open private comp_norm comp_cross from Ricci5.KummerMarkedWedge

theorem frame_raw (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) :
    M.wedgeInFrame F = raw ((M.tip (index F.index)).scale.relativeDensity y) (p (index F.index)) := by
  let b := index F.index
  let m := M.tip b
  have coord (i : Fin 3) : (star m.rotation * component i * m.rotation).imI = unitCoord (p b) i := by
    have e := (M.period b true i).symm.trans ((h b).2.2.2 true i)
    rw [(h b).2.1] at e
    exact (eq_div_iff (show magnitude (p b) ≠ 0 by
      rw [← (h b).2.1]; exact (mul_pos Real.pi_pos (sq_pos_of_pos (M.tip b).scale.ha)).ne')).mpr e
  have hm := M.active F.index b hf
  change geometricInFrame m F = raw (m.scale.relativeDensity y) (p b)
  ext i j
  simp only [geometricInFrame,m.squareInFrame_eq F hm (component i) rfl,
    m.squareInFrame_eq F hm (component j) rfl,
    m.squareInFrame_eq F hm (component i+component j) (by simp [component,imaginary]),
    mul_add,add_mul,Quaternion.imI_add,coord,comp_norm,comp_cross,raw]
  ring

theorem frame_sum (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    (i j : Fin 3) :
    M.wedgeInFrame F i j = (1 : TripleMatrix) i j +
      ∑ b, localDefect (M.tip b).scale b y * unitCoord (p b) i * unitCoord (p b) j := by
  rw [M.frame_raw h F hf,Matrix.one_apply]
  obtain ⟨k,v,rfl⟩ := F
  cases k with
  | window t =>
    have off (b : Tip) : localDefect (M.tip b).scale b ((ChartIndex.window t).param v)=0 :=
      ite_eq_right (M.active (.window t) b hf b)
    have he := (M.tip (index (.window t))).scale.relativeDensity_exterior
      (M.active (.window t) (index (.window t)) hf)
    change raw ((M.tip (index (.window t))).scale.relativeDensity _) _ i j=_
    simp [he,raw,off]
  | cap b side =>
    let y := (ChartIndex.cap b side).param v
    have off (P : BackgroundScale) (c : Tip) (hne : c ≠ b) : localDefect P c y = 0 := by
      have ht : blowdown y ∈ tipBall b :=
        (mem_tipBall_iff b _).mpr ((param_mem b side v).1.trans_le gate_le_quarter)
      apply ite_eq_right
      intro hc
      have hk : radius c (blowdown y)<1/4 := hc.1.trans_lt (by norm_num [gateRadius])
      exact disjoint_left.mp (quotient_balls_disjoint hne) ((mem_tipBall_iff c _).mpr hk) ht
    have d : (M.tip b).scale.relativeDensity y =
        1 + localDefect (M.tip b).scale b y := by
      change 1 + ∑ c, localDefect (M.tip b).scale c y = _
      rw [Finset.sum_eq_single b (fun c _ hc => off _ c hc) (by simp)]
    rw [Finset.sum_eq_single b (fun c _ hc => by rw [off _ c hc,zero_mul,zero_mul]) (by simp)]
    change raw ((M.tip b).scale.relativeDensity y) (p b) i j = _
    simp only [raw,d,add_sub_cancel_left]
    rfl


theorem wedge_integral (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (i j : Fin 3) :
    Integrable (fun y => M.wedgeDensity y i j) flatMeasure ∧
    (∫ y, M.wedgeDensity y i j ∂flatMeasure) = intersection p i j := by
  let f (b : Tip) (y : Resolved) :=
    localDefect (M.tip b).scale b y * unitCoord (p b) i * unitCoord (p b) j
  have hf (b : Tip) (_ : b ∈ Finset.univ) : Integrable (f b) flatMeasure :=
    (((local_integral _ b).1.mul_const _).mul_const _)
  have val (b : Tip) : (∫ y, f b y ∂flatMeasure) = -(p b i*p b j)/2 := by
    unfold f unitCoord
    rw [integral_mul_const,integral_mul_const,(local_integral _ b).2,
      ← (h b).2.1]
    have a := (M.tip b).scale.ha
    field_simp
  have e : (fun y => M.wedgeDensity y i j) =
      fun y => (1 : TripleMatrix) i j + ∑ b, f b y :=
    funext fun y => M.frame_sum h _ (M.atlas.frame_active y) i j
  rw [e]
  refine ⟨(integrable_const _).add (integrable_finsetSum _ hf),?_⟩
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hf),integral_finsetSum _ hf]
  simp only [val,integral_const,probReal_univ,one_smul,intersection,← Finset.sum_div,
    Finset.sum_neg_distrib]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
