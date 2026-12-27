import Ricci5.KummerOrbitVariationChart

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


variable {M N : IndependentMarking} {v w : OrbitSeq}

def orbitDiff (c : ℝ) (v : OrbitSeq) (d : ℝ) (w : OrbitSeq) : OrbitSeq :=
  fun n => ⟨fun i => cutCov (fun _ => c) ((v n).val i) - cutCov (fun _ => d) ((w n).val i),
    fun i => smoothCovector_sub (cutCov_smooth contMDiff_const ((v n).property i))
      (cutCov_smooth contMDiff_const ((w n).property i))⟩

theorem frameExact_scale {a : RealCovector} (ha : SmoothCovector a)
    {y : Resolved} (F : SurfaceFrame y) (c : ℝ) :
    exactTest (cutCov (fun _ => c) a) F.index F.parameter.val =
      c • exactTest a F.index F.parameter.val := by
  unfold exactTest
  rw [dOne_cut a ha contMDiff_const F,
    show inCoordinates F (fun _ => c) = fun _ => c from rfl,fderiv_fun_const]
  have zero (w : ChartDual) : simpleTwo 0 w = 0 := by
    ext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,simpleTwo_eval]
    simp
  rw [Pi.zero_apply,zero,add_zero]

theorem orbitDiff_limit (hv : AllFrames v) (hw : AllFrames w)
    (c d : ℝ) {y : Resolved} (F : SurfaceFrame y) :
    Tendsto (fun n => frameExact (orbitDiff c v d w n) F) atTop
      (𝓝 (c • orbitLimit v F - d • orbitLimit w F)) := by
  apply (((hv F).limit.const_smul c).sub ((hw F).limit.const_smul d)).congr
  intro n
  funext i
  symm
  unfold frameExact orbitDiff
  rw [exactTest_sub_frame (cutCov_smooth contMDiff_const ((v n).property i))
    (cutCov_smooth contMDiff_const ((w n).property i)) F,
    frameExact_scale ((v n).property i),frameExact_scale ((w n).property i)]
  rfl

theorem ModeSite.correction_diff (b : ModeSite) (hv : AllFrames v) (hw : AllFrames w)
    (c d : ℝ) {x : C2} (hx : x ∈ modeBall) :
    b.correction (orbitDiff c v d w) x = c • b.correction v x - d • b.correction w x := by
  have cv : AllFrames (orbitDiff c v d w) := fun F => ⟨_,orbitDiff_limit hv hw c d F⟩
  let F := b.i.atParam ⟨_,b.inside x hx⟩
  have e := tendsto_nhds_unique (cv F).limit (orbitDiff_limit hv hw c d F)
  funext i
  simp only [correction,Pi.sub_apply,Pi.smul_apply]
  rw [(patchLimit_frame cv b.i b.o b.r b.t x (b.inside x hx)).2,
    (patchLimit_frame hv b.i b.o b.r b.t x (b.inside x hx)).2,
    (patchLimit_frame hw b.i b.o b.r b.t x (b.inside x hx)).2,e,
    Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,map_sub,map_smul,map_smul]

theorem RowBounded.diff (hv : RowBounded M v) (hw : RowBounded M w) (c d : ℝ) :
    RowBounded M (orbitDiff c v d w) := by
  obtain ⟨B,hb⟩ := hv.bound
  obtain ⟨C,hc⟩ := hw.bound
  refine ⟨fun F => ⟨_,orbitDiff_limit hv.frames hw.frames c d F⟩,
    2*c^2*B+2*d^2*C,?_⟩
  intro n y
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hb n y) (by positivity : 0 ≤ 2*c^2))
    (mul_le_mul_of_nonneg_left (hc n y) (by positivity : 0 ≤ 2*d^2)))
  unfold tripleRowEnergy
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [rowEnergy,orbitDiff,M.pairedDerivative_sub (cutCov_smooth contMDiff_const ((v n).property i))
    (cutCov_smooth contMDiff_const ((w n).property i)),M.paired_scale ((v n).property i),
    M.paired_scale ((w n).property i),Pi.smul_apply,dotProduct,Pi.sub_apply,smul_eq_mul]
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [sq_nonneg (c * M.pairedDerivative ((v n).val i) y j +
    d * M.pairedDerivative ((w n).val i) y j)]


theorem ParameterChange.row_bounded {A B : Mat} {δ : ℝ} {p : Labels} {s : Tip → Bool}
    (c : ParameterChange M N A B δ) (r : N.Realizes p s) (d : N.densityClose)
    (hv : AllFrames v) (bd : ∀ n y, N.tripleEnergy (v n).val y ≤ 1/64) :
    RowBounded M v := by
  refine ⟨hv,(2+6*δ)*(1/64),?_⟩
  intro n y
  have dp := c.nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_left (bd n y) (by positivity : 0 ≤ 2+6*δ))
  rw [tripleRowEnergy,tripleEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let a := (v n).val i
  have e (j) : (M.pairedDerivative a y j)^2 ≤ 2 * (N.pairedDerivative a y j)^2 +
      2 * (δ * N.exactEnergy a y) := by
    nlinarith only [(c.rows ((v n).property i) y j).1,
      sq_nonneg (M.pairedDerivative a y j - 2 * N.pairedDerivative a y j)]
  have cmp : M.rowEnergy a y ≤ 2*N.rowEnergy a y + 6*(δ*N.exactEnergy a y) := by
    simp only [rowEnergy,dotProduct,Fin.sum_univ_three]
    linarith only [e 0,e 1,e 2]
  change M.rowEnergy a y ≤ (2+6*δ)*N.exactEnergy a y
  unfold exactEnergy at *
  linarith only [cmp,(N.energy_window r a y (d y) le_rfl).1,(N.energy_signs r a y).2]

def orbitChord (v w : OrbitSeq) := orbitDiff 1 w 1 v

theorem RowBounded.chord (hv : RowBounded M v) (hw : RowBounded M w) :
    RowBounded M (orbitChord v w) := hw.diff hv 1 1

theorem ModeSite.correction_chord (b : ModeSite) (hv : AllFrames v) (hw : AllFrames w)
    {x : C2} (hx : x ∈ modeBall) :
    b.correction (orbitChord v w) x = b.correction w x - b.correction v x := by
  rw [orbitChord,b.correction_diff hw hv _ _ hx,one_smul,one_smul]

end Ricci5.Kummer.Forms.IndependentMarking
