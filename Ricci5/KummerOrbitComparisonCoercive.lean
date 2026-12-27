import Ricci5.KummerOrbitComparisonTransfer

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
local instance instComparisonCoerciveTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {b : Tip} {p : Labels} {σ : Tip → Bool}
  {R K q D H : ℝ} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {g : GaugeMetric} {Z : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

theorem PointwiseSolution.form_coercive (sol : M.PointwiseSolution A (R^8) K q D H u)
    (hr : 0 < R) (r : M.Realizes p σ) (d : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (small : |K * gain (R^8)| ≤ 1/8) (y : Resolved) (B : Two) :
    let F := M.atlas.frame y
    7 * M.formEnergy F B + 8 * framePair F B B ≤
      64 * rowSquare (fun j => framePair F B (M.limitTriple A u F j)) := by
  intro F
  let v := M.pairRows F.index F.parameter.val B
  let w := fun j => framePair F B (orbitLimit u F j)
  let t := fun j => framePair F B (M.limitTriple A u F j)
  have eq : t + (-w) = A *ᵥ v := by
    funext j
    change framePair F B (M.markedTest (axis (A j)) F.index F.parameter.val + orbitLimit u F j)
      + -w j = _
    rw [framePair_swap,framePair_add,framePair_swap,framePair_swap _ (orbitLimit u F j)]
    unfold w
    rw [add_neg_cancel_right]
    exact (M.axisSymbol_eval A F.index F.parameter.val B j).symm
  have cv : AllFrames u := fun G => sol.convergence G
  have hf := M.atlas.frame_active y
  have bound : rowSquare w ≤ M.formEnergy F B * (1/64) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (sol.density_small (pow_pos hr 8) small y)
      (formEnergy_nonneg r hf B))
    rw [←cv.formEnergy_sum r hf,Finset.mul_sum]
    exact Finset.sum_le_sum (s:=Finset.univ) fun j _ => by
      simpa only [sq] using formEnergy_cauchy r hf B (orbitLimit u F j)
  have inv : A⁻¹ * A = 1 := by
    have l : A * (intersection p * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans hn
    rw [Matrix.inv_eq_right_inv l]
    exact mul_eq_one_comm.mp l
  have nv := normalizer_inverse_nonexpansive hn (A *ᵥ v)
  rw [mulVec_mulVec,inv,one_mulVec] at nv
  have bd := rowSquare_add t (-w)
  rw [eq,show rowSquare (-w) = rowSquare w by
    rw [rowSquare,neg_dotProduct,dotProduct_neg,neg_neg];rfl] at bd
  have nz : rowSquare v ≤ rowSquare (A *ᵥ v) := nv
  have le : M.formEnergy F B + framePair F B B ≤ 4 * rowSquare v := by
    rw [formEnergy,sub_add_cancel]
    linarith only [frameCoeff_bound (F:=F) r d B]
  change _ ≤ 64 * rowSquare t
  linarith only [bound,bd,nz,le]

def errorEnergy (M : IndependentMarking) (b : Tip) (X : Resolved → Two) (y : Resolved) :=
  M.formEnergy (M.atlas.frame y) (M.comparisonError b X y)

theorem GlobalModeData.error_coercive (data : M.GlobalModeData A u g Z P Q)
    (sol : M.PointwiseSolution A (R^8) K q D H u) (hr : 0 < R) (r : M.Realizes p σ)
    (d : M.densityClose) (hn : A * IndependentMarking.intersection p * Aᵀ = 1)
    (small : |K * gain (R^8)| ≤ 1/8) (b : Tip) :
    ∀ᵐ y ∂flatMeasure, 7 * M.errorEnergy b (Z b) y +
        8 * M.modePairing (M.comparisonError b (Z b)) (M.comparisonError b (Z b)) y ≤
      128 * (rowSquare (fun j => M.comparisonProjection b A u j y) + rowSquare (M.seedMoment A u b)) := by
  filter_upwards [(data.weak b).equation] with y hy
  let F := M.atlas.frame y
  let v := fun j => M.comparisonProjection b A u j y
  let w := M.seedMoment A u b
  have e : (fun j => framePair F (M.comparisonError b (Z b) y) (M.limitTriple A u F j)) =
      v + (-w) := by
    funext j
    rw [comparisonError,Pi.sub_apply,framePair_sub,sol.comparison_transfer,hy j]
    rfl
  apply (sol.form_coercive hr r d hn small y _).trans
  rw [e]
  have h := rowSquare_add v (-w)
  rw [show rowSquare (-w) = rowSquare w by
    rw [rowSquare,neg_dotProduct,dotProduct_neg,neg_neg];rfl] at h
  change _ ≤ 128 * (rowSquare v + rowSquare w)
  linarith only [h]


theorem GlobalModeData.error_measurable (data : M.GlobalModeData A u g Z P Q)
    (sol : M.PointwiseSolution A (R^8) K q D H u) (r : M.Realizes p σ)
    (d : M.densityClose) (hs : (M.tip b).scale.S < modeShell) :
    AEStronglyMeasurable (M.errorEnergy b (Z b)) flatMeasure := by
  let E := M.comparisonError b (Z b)
  let v := fun y => let F := M.atlas.frame y; M.pairRows F.index F.parameter.val (E y)
  have vm (j) : AEStronglyMeasurable (fun y => v y j) flatMeasure := by
    let V := M.markedTest (component j)
    have c : Continuous (M.modePairing (M.comparisonField b) (M.atFrame V)) := by
      rw [comparison_regular_pair (M.marked_regular (e:=component j) rfl)]
      exact (comparison_probe hs).1.pair_continuous (M.collarAtlas.marked_regular rfl)
    have s := (M.exceptional_regular b).pair_continuous (M.marked_regular (e:=component j) rfl)
    have m : Integrable (M.modePairing (Z b) (M.atFrame V)) flatMeasure := ((data.weak b).moments j).1
    have eq : (fun y => v y j) = M.modePairing (M.comparisonField b) (M.atFrame V) -
        (M.modePairing (M.seedField b) (M.atFrame V) + M.modePairing (Z b) (M.atFrame V)) := by
      funext y
      let F := M.atlas.frame y
      change framePair F (M.comparisonField b y - (M.seedField b y + Z b y)) (M.atFrame V y) = _
      rw [framePair_sub,framePair_add]
      rfl
    rw [eq]
    exact c.aestronglyMeasurable.sub (s.aestronglyMeasurable.add m.aestronglyMeasurable)
  have cm (i) : AEStronglyMeasurable (fun y => ((M.wedgeDensity y)⁻¹ *ᵥ v y) i) flatMeasure := by
    have l (j) := (M.wedgeDensity_inv_smooth r i j).continuous.aestronglyMeasurable.mul (vm j)
    simp only [mulVec,dotProduct,Fin.sum_univ_three]
    exact ((l 0).add (l 1)).add (l 2)
  have sm : AEStronglyMeasurable (fun y => ((M.wedgeDensity y)⁻¹ *ᵥ v y) ⬝ᵥ v y) flatMeasure := by
    have l (j) := (cm j).mul (vm j)
    simp only [dotProduct,Fin.sum_univ_three]
    exact ((l 0).add (l 1)).add (l 2)
  exact (aestronglyMeasurable_const (b:=(2:ℝ)) |>.mul sm).sub
    (data.comparison_null sol r d hs).1.aestronglyMeasurable

theorem GlobalModeData.moment_sq (data : M.GlobalModeData A u g Z P Q)
    (sol : M.PointwiseSolution A (R^8) K q D H u) (hr : 0 < R) (r : M.Realizes p σ)
    (d : M.densityClose) (hn : A * IndependentMarking.intersection p * Aᵀ = 1)
    (stay : ∀ n, M.WeightedEnergyBall (R^8) K (u n)) (b : Tip) :
    rowSquare (M.seedMoment A u b) ≤ 3 * (Real.pi*(M.tip b).scale.a^2)^2 := by
  rw [(r b).2.1]
  apply rowSquare_le
  intro j
  rw [data.seedMoment_eq sol r d (pow_pos hr 8) stay]
  have cs : (A j ⬝ᵥ p b)^2 ≤ (A j ⬝ᵥ A j) * (p b ⬝ᵥ p b) := by
    simpa only [dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A j) (p b)
  have m : p b ⬝ᵥ p b = (magnitude (p b))^2 := by
    rw [magnitude_sq,horizontal_sq,dotProduct,Fin.sum_univ_three]
    ring
  rw [m] at cs
  apply le_of_sq_le_sq _ (realizes_pos r b).le
  rw [sq_abs,div_pow,neg_sq]
  linarith only [cs,mul_le_mul_of_nonneg_right (M.normalizer_row_sq r hn d j)
    (sq_nonneg (magnitude (p b))),sq_nonneg (magnitude (p b))]

end Ricci5.Kummer.Forms.IndependentMarking
