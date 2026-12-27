import Ricci5.KummerOrbitExceptionalDual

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


variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {p : Labels} {σ : Tip → Bool}

theorem frame_parallelogram (M : IndependentMarking) (y : Resolved) (X Y : ChartTriple) :
    M.frameDensity y (X-Y) + M.frameDensity y (X+Y) =
      2*M.frameDensity y X + 2*M.frameDensity y Y := by
  have pfq (U V : Two) : formPf (U-V) + formPf (U+V) = 2*formPf U + 2*formPf V := by
    simp only [formPf,pf,ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.add_apply]
    ring
  unfold frameDensity
  dsimp only
  rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Pi.add_apply,map_add,map_sub,Matrix.mulVec_sub,Matrix.mulVec_add,
    sub_dotProduct,add_dotProduct,dotProduct_add,dotProduct_sub]
  have m (a b c d : Two) : a-b-(c-d) = a-c-(b-d) := by abel
  have n (a b c d : Two) : a+b-(c+d) = a-c+(b-d) := by abel
  rw [m,n]
  simp only [neg_div,←sub_eq_add_neg]
  generalize Complex.normSq _ = s
  generalize X i - M.markedPlane _ _ _ = U
  generalize Y i - M.markedPlane _ _ _ = V
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  linear_combination -s⁻¹ * pfq U V

theorem frame_gap_point (M : IndependentMarking) (h : M.Realizes p σ) (y : Resolved)
    (b c d : SmoothPotentialTriple) :
    M.tripleEnergy (b.val-c.val) y ≤
      2*M.tripleEnergy (d.val-c.val) y + 2*M.tripleEnergy (d.val-b.val) y := by
  let F := M.atlas.frame y
  let sub (v w : SmoothPotentialTriple) : SmoothPotentialTriple :=
    ⟨v.val-w.val,fun i => smoothCovector_sub (v.property i) (w.property i)⟩
  have e (v w) : frameExact (sub v w) F = frameExact v F - frameExact w F := by
    funext i
    exact exactTest_sub_frame (v.property i) (w.property i) F
  have k := M.frame_parallelogram y (frameExact d F-frameExact c F) (frameExact d F-frameExact b F)
  rw [show frameExact d F-frameExact c F-(frameExact d F-frameExact b F) =
      frameExact b F-frameExact c F by abel,
    show frameExact d F-frameExact c F+(frameExact d F-frameExact b F) =
      frameExact (sub (sub d c) (sub b d)) F by simp only [e];abel] at k
  have pos := M.tripleEnergy_nonneg h (sub (sub d c) (sub b d)).val y
  rw [←M.frameDensity_exact y (sub (sub d c) (sub b d))] at pos
  rw [←M.frameDensity_sub,←M.frameDensity_sub,←M.frameDensity_sub,←k]
  exact le_add_of_nonneg_right pos


theorem PointwiseSolution.orbit_gap (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p σ) (hq : q ∈ Icc (0:ℝ) 1) (dp : 0 ≤ D) (n : ℕ) :
    M.energyGap (u n) (u 0) ≤ 4*D := by
  let f := fun j y => M.frameDensity y (M.atlasLimit u y - frameExact (u j) (M.atlas.frame y))
  have bd (j : ℕ) : Integrable (f j) flatMeasure ∧ (∫ y, f j y ∂flatMeasure) ≤ D :=
    ⟨(sol.energy.energy j).2.1,(sol.energy.energy j).2.2.trans
      (mul_le_of_le_one_left dp (pow_le_one₀ hq.1 hq.2))⟩
  have pt (y) : M.tripleEnergy ((u n).val-(u 0).val) y ≤ 2*f 0 y + 2*f n y := by
    have cv (j : ℕ) : Tendsto (fun m => M.tripleEnergy ((u m).val-(u j).val) y)
        atTop (𝓝 (f j y)) := by
      simp_rw [←M.frameDensity_sub]
      exact ((M.frameDensity_cont y).tendsto _).comp
        ((sol.convergence (M.atlas.frame y)).limit.sub tendsto_const_nhds)
    exact ge_of_tendsto (((cv 0).const_mul 2).add ((cv n).const_mul 2))
      (Eventually.of_forall fun m => M.frame_gap_point h y (u n) (u 0) (u m))
  have l := integral_mono (M.energyGap_integrable h (u n) (u 0))
    (((bd 0).1.const_mul 2).add ((bd n).1.const_mul 2)) pt
  simp only [Pi.add_apply] at l
  rw [integral_add ((bd 0).1.const_mul 2) ((bd n).1.const_mul 2),
    integral_const_mul,integral_const_mul] at l
  unfold energyGap
  linarith only [l,(bd 0).2,(bd n).2]

theorem window_local_error {R θ V : ℝ} (hr : 0 < R) (ht : 0 < θ) (hv : 0 ≤ V)
    (y : Resolved) (hy : R ≤ radiusAt (R^8) y) :
    (V * R^60) / (θ * radiusAt (R^8) y)^4 ≤ V / θ^4 * localError (R^8) y := by
  have rp := hr.trans_le hy
  have wp : 0 < physicalWeight (R^8) y := Real.rpow_pos_of_pos rp _
  rw [localError,mul_pow]
  field_simp
  simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left (outer_factor hr y hy) hv

end Ricci5.Kummer.Forms.IndependentMarking
