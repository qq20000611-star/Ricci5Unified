import Ricci5.KummerOrbitExceptionalRows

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

theorem PointwiseSolution.rows_continuous (sol : M.PointwiseSolution A a K q D H u)
    (hv : M.RegularTest V) (j : Fin 3) : Continuous (fun y => M.limitRows A u V y j) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨i,inst,o,r,t,e,hr,ht,dom,reg,eq⟩ := sol.classical y
  let B := fun z j => M.localTriple A u i o r t j z
  have h0 : (0:C2) ∈ ball (0:C2) (1/2) := mem_ball_self (by norm_num)
  have sub : ball (0:C2) (1/2) ⊆ M.zoomDomain i o r t :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom)
  have ho : o ∈ i.chart.target := by
    simpa [zoom] using (show zoom o r t 0 ∈ i.chart.target from (sub h0).1)
  have hy : y ∈ i.chart.source := e ▸ i.chart.map_target ho
  let f := fun z => stretchMap r⁻¹ t⁻¹ (i.chart z - o)
  have cf : ContinuousAt f y :=
    (stretchMap _ _).continuous.continuousAt.comp
      ((i.chart.continuousAt hy).sub continuousAt_const)
  have fy : f y = 0 := by simp [f,←e,i.chart.right_inv ho]
  have tf : Tendsto f (𝓝 y) (𝓝 0) := fy ▸ cf.tendsto
  have inv (v : C2) : stretchMap r t (stretchMap r⁻¹ t⁻¹ v) = v := by
    change (r • r⁻¹ • v.1,t • t⁻¹ • v.2) = v
    rw [smul_inv_smul₀ hr.ne',smul_inv_smul₀ ht.ne']
  have cb (k) : ContinuousAt (fun z => B z k) 0 :=
    ((reg k).contDiffAt (isOpen_ball.mem_nhds h0)).continuousAt
  let p : i.domain := ⟨zoom o r t 0,i.chart_target ▸ (sub h0).1⟩
  have sv : ContinuousAt (V i) (zoom o r t 0) := (hv.smooth (i.atParam p)).continuousAt
  have cv : ContinuousAt (zoomTest V i o r t) 0 :=
    (liftTwo r t).continuous.continuousAt.comp (sv.comp (zoom_smooth o r t).continuous.continuousAt)
  have c : ContinuousAt (fun z => wedgeCoordinates (B z)
      (zoomTest V i o r t z) j) 0 :=
    (cross_continuous.continuousAt.comp ((cb j).prodMk_nhds cv)).div
      (continuousAt_const.mul (pf_continuous.continuousAt.comp (cb 0)))
      (mul_ne_zero two_ne_zero (unitWedge_of_gram i (eq 0 h0).2).pos.ne')
  apply (show ContinuousAt _ y from (show ContinuousAt _ (f y) from fy.symm ▸ c).comp cf).congr_of_eventuallyEq
  filter_upwards [tf.eventually (isOpen_ball.eventually_mem h0),
    i.chart.open_source.eventually_mem hy] with z hb hs
  simpa only [Function.comp_apply,B,f,zoom,inv,add_sub_cancel,i.chart.left_inv hs] using
     (congrFun (sol.rows_zoom hv i o hr ht (sub hb)) j).symm

theorem PointwiseSolution.seed_continuous (sol : M.PointwiseSolution A a K q D H u)
    (b : Tip) (j : Fin 3) : Continuous (fun y => M.limitRows A u (M.exceptionalSeed b) y j) := by
  exact sol.rows_continuous (M.exceptional_regular b) j

theorem PointwiseSolution.correction_moment (sol : M.PointwiseSolution A a K q D H u)
    {w : RealCovector} (hw : SmoothCovector w) (j : Fin 3) :
    Integrable (fun y => M.correctionRows u w y j) flatMeasure ∧
    (∫ y, M.correctionRows u w y j ∂flatMeasure) = 0 := by
  simp only [correctionRows,framePair_swap _ (exactTest _ _ _)]
  exact sol.energy.closed j w hw

def seedMoment (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple) (b : Tip) :=
  moment (M.limitRows A u (M.exceptionalSeed b))

theorem PointwiseSolution.representative_moments (sol : M.PointwiseSolution A a K q D H u)
    (b : Tip) {w : RealCovector} (hw : SmoothCovector w) :
    (∀ j, Integrable (fun y => M.representativeData A u b (M.seedMoment A u b) w y j) flatMeasure) ∧
    moment (M.representativeData A u b (M.seedMoment A u b) w) = 0 := by
  let v := M.seedMoment A u b
  let g := fun y => v - M.limitRows A u (M.exceptionalSeed b) y - M.correctionRows u w y
  have si (k) := (sol.seed_continuous b k).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have ci (k) := (sol.correction_moment hw k).1
  have di (k) : Integrable (fun y => v k - M.limitRows A u (M.exceptionalSeed b) y k) flatMeasure := (integrable_const (μ:=flatMeasure) (v k)).sub (si k)
  have hz (k) : (∫ y, g y k ∂flatMeasure) = 0 := by
    simp only [g,Pi.sub_apply]
    rw [integral_sub (di k) (ci k),integral_sub (integrable_const _) (si k),
      (sol.correction_moment hw k).2]
    simp [v,seedMoment,moment]
  have term (j k : Fin 3) (_ : k ∈ Finset.univ) :
      Integrable (fun y => A⁻¹ j k * g y k) flatMeasure :=
    ((di k).sub (ci k)).const_mul _
  change (∀ j, Integrable (fun y => (A⁻¹ *ᵥ g y) j) flatMeasure) ∧ moment (fun y => A⁻¹ *ᵥ g y) = 0
  refine ⟨fun j => integrable_finsetSum _ (term j),?_⟩
  funext j
  simp only [moment,mulVec,dotProduct,integral_finsetSum _ (term j),
    integral_const_mul,hz,mul_zero,Finset.sum_const_zero,Pi.zero_apply]

end Ricci5.Kummer.Forms.IndependentMarking
