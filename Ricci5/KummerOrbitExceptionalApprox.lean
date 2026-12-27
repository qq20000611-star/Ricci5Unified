import Ricci5.KummerOrbitExceptionalCriterion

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

theorem smooth_zero_approx {f : Resolved → Period} (hf : Continuous f)
    (hz : moment f = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, SmoothRows g ∧ moment g = 0 ∧ ∀ y j, |g y j - f y j| ≤ ε := by
  have e : 0 < ε/2 := half_pos hε
  obtain ⟨v,hv,_⟩ := hf.exists_contMDiff_approx realModel ∞
    (continuous_const (y:=ε/2)) (fun _ => e)
  have vi (j) : Integrable (fun y => v y j) flatMeasure := ((continuous_apply j).comp v.contMDiff.continuous).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have fi (j) : Integrable (fun y => f y j) flatMeasure := ((continuous_apply j).comp hf).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have bd (y j) : |v y j - f y j| ≤ ε/2 := by
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm (v y - f y) j).trans (by simpa [dist_eq_norm] using (hv y).le)
  have mb (j) : |moment v j| ≤ ε/2 := by
    have z : (∫ y, f y j ∂flatMeasure) = 0 := congrFun hz j
    change |∫ y, v y j ∂flatMeasure| ≤ _
    rw [←sub_zero (∫ y, v y j ∂flatMeasure),←z,←integral_sub (vi j) (fi j)]
    apply abs_integral_le_integral_abs.trans
    simpa using integral_mono ((vi j).sub (fi j)).abs (integrable_const (ε/2)) (fun y => bd y j)
  refine ⟨fun y => v y - moment v,contMDiff_pi_space.mp
    (v.contMDiff.sub (contMDiff_const (c:=moment v))),?_,?_⟩
  · funext j
    simp only [moment,Pi.sub_apply]
    rw [integral_sub (vi j) (integrable_const _)]
    simp
  · intro y j
    simp only [Pi.sub_apply,sub_right_comm]
    exact (abs_sub _ _).trans (by linarith [bd y j,mb j])

theorem PointwiseSolution.data_continuous (sol : M.PointwiseSolution A a K q D H u)
    (b : Tip) (v : Period) {w : RealCovector} (hw : SmoothCovector w) :
    Continuous (M.representativeData A u b v w) := by
  have c (j) : Continuous (fun y => M.correctionRows u w y j) := by
    have l := sol.rows_continuous (M.exact_regular hw) j
    have m := M.testPair_smooth (M.exact_regular hw) (M.marked_regular (e:=axis (A j)) rfl)
    convert l.sub m.continuous using 1
    funext y
    simp only [limitRows,limitTriple,Pi.sub_apply,testPair,correctionRows]
    rw [framePair_swap _ _ (_ + _),framePair_add,framePair_swap _ (orbitLimit _ _ _),
      framePair_swap _ (markedTest _ _ _ _)]
    exact (add_sub_cancel_left _ _).symm
  apply continuous_pi
  intro j
  exact continuous_finsetSum Finset.univ fun k _ => (continuous_const (y:=A⁻¹ j k)).mul
    (((continuous_const (y:=v k)).sub (sol.seed_continuous b k)).sub (c k))

theorem PointwiseSolution.approx_step (sol : M.PointwiseSolution A a K q D H u)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8)
    (g : GaugeMetric) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    (b : Tip) {w : RealCovector} (hw : SmoothCovector w) {ε : ℝ} (he : 0 < ε) :
    ∃ z : RealCovector, SmoothCovector z ∧ M.weightedCodifferential g z = 0 ∧
    ∀ y j, |M.pairedDerivative z y j -
      M.representativeData A u b (M.seedMoment A u b) w y j| ≤ ε := by
  obtain ⟨f,hf,hz,bd⟩ := smooth_zero_approx (sol.data_continuous b _ hw)
    (sol.representative_moments b hw).2 he
  obtain ⟨z,⟨sz,cz,ez⟩,_⟩ := (M.smooth_coulomb_iff h hp g gap hf).mpr hz
  exact ⟨z,sz,cz,ez.symm ▸ bd⟩

end Ricci5.Kummer.Forms.IndependentMarking
