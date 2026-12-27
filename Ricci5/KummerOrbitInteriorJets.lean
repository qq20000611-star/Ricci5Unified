import Ricci5.KummerOrbitWeakPatches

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

theorem half_zoom_inside {x : C2} (hx : x ∈ closedBall (0:C2) (1/2)) :
    MapsTo (zoom x (1/2) (1/2)) (closedBall (0:C2) 1) (closedBall (0:C2) 1) := by
  intro y hy
  apply mem_closedBall_zero_iff.mpr
  change ‖x + (1/2:ℝ) • y‖ ≤ 1
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy]

theorem interior_row_energy {x : C2} (hx : x ∈ closedBall (0:C2) (1/2))
    {B : C2 → Two} (sm : ∀ z ∈ closedBall (0:C2) 1, ContDiffAt ℝ ∞ B z) (l : List C2) :
    ballEnergy 1 (jetList l (B ∘ zoom x (1/2) (1/2))) ≤ 16 * ballEnergy 1 (jetList l B) := by
  let K := closedBall (0:C2) 1
  let g := zoom x (1/2) (1/2)
  let f := fun z => ‖jetList l B z‖^2
  let d := fun z => ‖jetList l (B ∘ g) z‖^2
  have hk : IsCompact K := isCompact_closedBall _ _
  have gc : ContDiff ℝ ∞ g := zoom_smooth _ _ _
  have fi : Integrable (K.indicator f) windowHaar :=
    (integrable_indicator_iff hk.measurableSet).mpr
      ((show ContinuousOn f K from fun z hz =>
        ((jet_smooth l (sm z hz)).continuousAt.norm.pow 2).continuousWithinAt).integrableOn_compact hk)
  have di : Integrable (K.indicator d) windowHaar :=
    (integrable_indicator_iff hk.measurableSet).mpr
      ((show ContinuousOn d K from fun z hz =>
        ((jet_smooth l ((sm _ (half_zoom_inside hx hz)).comp z gc.contDiffAt)).continuousAt.norm.pow 2).continuousWithinAt).integrableOn_compact hk)
  have eq : windowHaar.map g = ENNReal.ofReal (16:ℝ) • windowHaar := by
    unfold g
    rw [zoom_measure x (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2)]
    norm_num
  have fm : Integrable (K.indicator f) (windowHaar.map g) := by
    rw [eq]; exact fi.smul_measure (by finiteness)
  have gm := gc.continuous.measurable.aemeasurable (μ:=windowHaar)
  have le : (∫ z, K.indicator d z ∂windowHaar) ≤ ∫ z, K.indicator f (g z) ∂windowHaar := by
    apply integral_mono di ((integrable_map_measure fm.aestronglyMeasurable gm).mp fm)
    intro z
    by_cases hz : z ∈ K
    · rw [Function.comp_apply,indicator_of_mem hz,indicator_of_mem (half_zoom_inside hx hz)]
      unfold d f g
      rw [jet_zoom_at l x z _ (sm _ (half_zoom_inside hx hz)),norm_smul,Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num))) 2
    rw [indicator_of_notMem hz]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [integral_indicator hk.measurableSet,← integral_map gm fm.aestronglyMeasurable,eq,
    integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,
    integral_indicator hk.measurableSet] at le
  exact le

theorem interior_jets :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
      (o : C2) (r t : ℝ), closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t →
      ∀ (a : SmoothPotentialTriple) {D : ℝ}, SmoothWindow (chartTriple i o r t a) D →
      ∀ x ∈ closedBall (0:C2) (1/2), ∀ l : List C2, Short l → l.length ≤ 4 →
        ‖jetList l (chartTriple i o r t a) x‖^2 ≤ C*D := by
  obtain ⟨H,hp,bd⟩ := jets_point
  refine ⟨256*(H*16),by positivity,?_⟩
  intro M i inst o r t dom a D reg x hx l hs hl
  have dp : 0 ≤ D := (sq_nonneg _).trans (reg.2 [] (by simp [Short]) (by simp))
  let c : ℝ := 1/2
  let B := chartTriple i o r t a
  let g := zoom x c c
  let U := M.zoomDomain i (zoom o r t x) (r*c) (t*c)
  have sub : closedBall (0:C2) 1 ⊆ U := by
    intro z hz
    change zoom (zoom o r t x) (r*c) (t*c) z ∈ M.activeChart i
    rw [zoom_nested]
    exact dom (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) (half_zoom_inside hx hz))
  have sm (z) (hz : z ∈ closedBall (0:C2) 1) : ContDiffAt ℝ ∞ B z :=
    chartTriple_smooth a (i.chart_target ▸ (dom
      (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hz)).1)
  have flat (j) : FlatSystem 0 U (rowField (B ∘ g) j) := by
    rw [show B ∘ g = _ from (nested_triple i o x r t (by norm_num : 0 < c) a).symm]
    intro z hz
    have dz : zoom (zoom o r t x) (r*c) (t*c) z ∈ i.domain := i.chart_target ▸ hz.1
    obtain ⟨smooth,cl⟩ := scaledExact_regular (a.property j) dz
    exact ⟨smooth,cl,fderiv_const_apply (0:Period)⟩
  have en : EnergyJets 1 (B ∘ g) 8 (16*D) := by
    intro m mh len j
    have row (z) (hz : z ∈ closedBall (0:C2) 1) : ContDiffAt ℝ ∞ (rowField B j) z :=
      contDiffAt_pi.mp (sm z hz) j
    exact (interior_row_energy hx row m).trans
      (mul_le_mul_of_nonneg_left (reg.1 m mh len j) (by norm_num))
  have pt := bd U (M.zoomDomain_open _ _ _ _) sub _ flat _ (by positivity) en l hs hl
  have sx := sm x (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 1) hx)
  change ‖jetList l (B ∘ zoom x c c) 0‖^2 ≤ _ at pt
  rw [jet_zoom l x c sx,norm_smul,Real.norm_eq_abs,abs_of_pos
    (pow_pos (by norm_num : 0 < c) _),mul_pow] at pt
  have low : (1/16:ℝ) ≤ c^l.length :=
    (by norm_num : (1/16:ℝ) ≤ c^4).trans
      (pow_le_pow_of_le_one (by norm_num : 0 ≤ c) (by norm_num) hl)
  have le := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) low 2)
    (sq_nonneg ‖jetList l B x‖)).trans pt
  change ‖jetList l B x‖^2 ≤ _
  linarith only [le]

theorem patch_lipschitz (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (o : C2) (r t D : ℝ) (dom : closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a : SmoothPotentialTriple, SmoothWindow (chartTriple i o r t a) D →
    ∀ l : List C2, Short l → l.length ≤ 3 →
    ∀ x ∈ closedBall (0:C2) (1/2), ∀ y ∈ closedBall (0:C2) (1/2),
    dist (jetList l (chartTriple i o r t a) x) (jetList l (chartTriple i o r t a) y) ≤
      L * dist x y := by
  obtain ⟨C,_,bd⟩ := interior_jets
  refine ⟨Real.sqrt (C*D),Real.sqrt_nonneg _,?_⟩
  intro a reg l hs len x hx y hy
  let B := chartTriple i o r t a
  have sm (z) (hz : z ∈ closedBall (0:C2) (1/2)) : ContDiffAt ℝ ∞ B z :=
    chartTriple_smooth a (i.chart_target ▸ (dom
      (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) hz)).1)
  rw [dist_eq_norm,dist_eq_norm]
  apply (convex_closedBall (0:C2) (1/2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun z hz => (jet_smooth l (sm z hz)).differentiableAt (by simp)) _ hy hx
  intro z hz
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro v hv
  have sh : Short (l ++ [v]) := by
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact hs _ h
    rw [List.mem_singleton.mp h,hv]
  have e := bd M i o r t dom a reg z hz _ sh (by simp;omega)
  rw [jet_append] at e
  exact Real.le_sqrt_of_sq_le e

end Ricci5.Kummer.Forms.IndependentMarking
