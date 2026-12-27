import Ricci5.KummerGlobalBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The determinant relative to the nowhere vanishing holomorphic two-form
and its explicitly invariant weighted reference measure on the resolution. -/
noncomputable section
open Set Function MeasureTheory Filter Classical
namespace Ricci5.Kummer
open CanonicalForm CapMetric MetricRigidity

namespace BackgroundScale

def relativeDensity (P : BackgroundScale) (y : Resolved) : ℝ :=
  1+∑ b : Tip, if y∈closedCore P.S b then Radial.density P.a P.S (denominator b (blowdown y))-1 else 0

theorem relativeDensity_exterior (P : BackgroundScale) {y : Resolved} (hy : y∈exterior P.S) :
    P.relativeDensity y=1 := by
  have hn (b : Tip) : y∉closedCore P.S b := hy b
  simp [relativeDensity,hn]

theorem relativeDensity_cap (P : BackgroundScale) (b : Tip) (s : Bool) (p : affineDomain) :
    P.relativeDensity (chartParam b s p)=capD P.a P.S p := by
  let y := chartParam b s p
  have ht : blowdown y∈tipBall b := (mem_tipBall_iff b _).mpr ((param_mem b s p).1.trans_le gate_le_quarter)
  have ho (c : Tip) (hne : c≠b) : y∉closedCore P.S c := by
    intro hc
    have hk : radius c (blowdown y)<1/4 := hc.1.trans_lt (by norm_num [gateRadius])
    exact disjoint_left.mp (quotient_balls_disjoint hne) ((mem_tipBall_iff c _).mpr hk) ht
  by_cases h : y∈closedCore P.S b
  · change 1+(∑ c : Tip, if y∈closedCore P.S c then _ else 0)=_
    rw [Finset.sum_eq_single (s:=Finset.univ) b (fun c _ hne => if_neg (ho c hne)) (by simp),if_pos h]
    rw [show denominator b (blowdown y)=radiusSq p from (cap_radius_data b s p).2]
    unfold capD
    ring
  · have he : y∈exterior P.S := fun c => by by_cases hc : c=b; simpa only [hc] using h; exact ho c hc
    rw [P.relativeDensity_exterior he]
    exact (Radial.outer_model P.a P.hS (exterior_cap_flat P.fit b s p he)).2.symm

theorem relativeDensity_positive (P : BackgroundScale) (y : Resolved) : 0<P.relativeDensity y := by
  obtain ⟨i,p,rfl,h⟩ := active_charts_cover P.fit y
  cases i with
  | window => rw [P.relativeDensity_exterior h]; norm_num
  | cap b s =>
    rw [show (ChartIndex.cap b s).param p=chartParam b s p from rfl,P.relativeDensity_cap b s p]
    exact capD_pos P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small _

theorem relativeDensity_shift (P : BackgroundScale) (b : Tip) (y : Resolved) :
    P.relativeDensity (resolvedShift b y)=P.relativeDensity y := by
  obtain ⟨i,p,rfl,h⟩ := active_charts_cover P.fit y
  cases i with
  | window t =>
    rw [P.relativeDensity_exterior h,P.relativeDensity_exterior ((exterior_shift _ _ _).2 h)]
  | cap c s =>
    change P.relativeDensity (resolvedShift b (chartParam c s p))=P.relativeDensity (chartParam c s p)
    rw [shift_chartParam b c s p,P.relativeDensity_cap (b+c) s p,P.relativeDensity_cap c s p]

def chartMatrix (P : BackgroundScale) : ChartIndex → C2 → Form
  | .window _ => fun _ => ⟨1,1,0⟩
  | .cap _ _ => backgroundMatrix P.a P.S

theorem matrix_represents_metric (P : BackgroundScale) (i : ChartIndex) (p : i.domain)
    (h : i.param p∈i.active P.S) (v w : C2) :
    matrixPair (P.chartMatrix i p) v w=
      P.metric (i.param p) ((i.atParam p).components.symm v) ((i.atParam p).components.symm w) := by
  rw [P.metric_chart_coordinates i p h]
  cases i with
  | window => simp [chartMatrix,matrixPair,chartFrame,euclideanFrame,HermitianCoframe.pair]
  | cap => exact background_matrix_pair _ _ _ _ _

theorem determinant_relative_to_area (P : BackgroundScale) (i : ChartIndex) (p : i.domain)
    (h : i.param p∈i.active P.S) :
    (P.chartMatrix i p).determinant=P.relativeDensity (i.param p)*Complex.normSq i.areaCoefficient := by
  cases i with
  | window => simp [P.relativeDensity_exterior h,chartMatrix,Form.determinant,ChartIndex.areaCoefficient]
  | cap b s =>
    change (backgroundMatrix P.a P.S p).determinant=P.relativeDensity (chartParam b s p)*_
    rw [background_determinant P.ha P.hS,P.relativeDensity_cap b s p]
    cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_div] <;> ring

theorem measurable_relativeDensity (P : BackgroundScale) : Measurable P.relativeDensity := by
  have hm : Measurable (Radial.density P.a P.S) := by
    have hc := (Radial.cutoff_smooth.continuous_deriv (by simp)).measurable
    unfold Radial.density
    fun_prop
  have hs (b : Tip) : MeasurableSet (closedCore P.S b) :=
    (measurableSet_le ((measurable_radius b).comp measurable_blowdown) measurable_const).inter
      (measurableSet_le ((measurable_denominator b).comp measurable_blowdown) measurable_const)
  unfold relativeDensity
  apply measurable_const.add
  apply Finset.measurable_fun_sum
  intro b _
  exact Measurable.ite (hs b) ((hm.comp ((measurable_denominator b).comp measurable_blowdown)).sub measurable_const) measurable_const

def referenceVolume (P : BackgroundScale) : Measure Resolved :=
  (resolvedMeasure (volume : Measure Torus)).withDensity (fun y => ENNReal.ofReal (P.relativeDensity y))

def metricCapOrbit (P : BackgroundScale) : CapOrbit P.referenceVolume :=
  densityCapOrbit volume _ (fun b => Eventually.of_forall fun y => congrArg ENNReal.ofReal (P.relativeDensity_shift b y))

theorem measure_slice_invariant (P : BackgroundScale) (b : Tip) :
    MeasurePreserving (measurableTranslation b) P.referenceVolume P.referenceVolume :=
  shift_preserves_density volume b _ (Eventually.of_forall fun y => congrArg ENNReal.ofReal (P.relativeDensity_shift b y))

end BackgroundScale
end Ricci5.Kummer
