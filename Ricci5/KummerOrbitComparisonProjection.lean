import Ricci5.KummerOrbitComparisonEnergy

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
local instance instComparisonProjectionTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {b : Tip} {p : Labels} {σ : Tip → Bool}
  {R K q D H : ℝ} {A : Mat} {u : ℕ → SmoothPotentialTriple}

def comparisonProjection (M : IndependentMarking) (b : Tip) (A : Mat)
    (u : ℕ → SmoothPotentialTriple) (j : Fin 3) (y : Resolved) :=
  M.collarAtlas.limitRows A u (M.comparisonTest b) y j

theorem PointwiseSolution.comparison_measurable (sol : M.PointwiseSolution A (R^8) K q D H u)
    (hs : (M.tip b).scale.S < modeShell) (j : Fin 3) :
    AEStronglyMeasurable (M.comparisonProjection b A u j) flatMeasure := by
  let N := M.collarAtlas
  let X := N.atFrame (M.comparisonTest b)
  let L := N.modePairing X (N.atFrame (N.markedTest (axis (A j))))
  let E (n : ℕ) := N.modePairing X (N.atFrame (exactTest ((u n).val j)))
  have l : Continuous L := (comparison_probe hs).1.pair_continuous (N.marked_regular rfl)
  have e (n) : Continuous (E n) :=
    (comparison_probe hs).1.pair_continuous (N.exact_regular ((u n).property j))
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (l.add (e n)).aestronglyMeasurable)
  filter_upwards with y
  let F := N.atlas.frame y
  let V := N.markedTest (axis (A j)) F.index F.parameter.val
  have z : M.comparisonProjection b A u j y =
      L y + framePair F (X y) (orbitLimit u F j) := by
    change framePair F (X y) (V + orbitLimit u F j) = framePair F (X y) V + _
    rw [framePair_swap,framePair_add,framePair_swap F V,framePair_swap F (orbitLimit u F j)]
  rw [z]
  exact tendsto_const_nhds.add (framePair_limit F (tendsto_const_nhds (x:=X y))
    (tendsto_pi_nhds.mp (sol.convergence F).limit j))

theorem PointwiseSolution.comparison_sq (sol : M.PointwiseSolution A (R^8) K q D H u)
    (hr : 0 < R) (r : M.Realizes p σ) (d : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (hs : (M.tip b).scale.S < modeShell) (ha : (M.tip b).scale.S^4 = (M.tip b).scale.a)
    (j : Fin 3) (y : Resolved) :
    (M.comparisonProjection b A u j y)^2 ≤
      12 * (M.comparisonSize b)^2 + 2 * (K*gain (R^8))^2 * M.comparisonEnergy b y := by
  let F := M.collarAtlas.atlas.frame y
  have hf : y ∈ F.index.active M.atlas.S := collar_active (M.collarAtlas.atlas.frame_active y)
  let X := M.collarAtlas.atFrame (M.comparisonTest b) y
  let B := M.axisField A F.index F.parameter.val j
  let Z := orbitLimit u F j
  let v := M.pairRows F.index F.parameter.val X
  have t : framePair F X B = A j ⬝ᵥ v := (M.axisSymbol_eval A F.index F.parameter.val X j).symm
  have vv : v ⬝ᵥ v ≤ 3 * (M.comparisonSize b)^2 := by
    change rowSquare v ≤ _
    unfold v
    rw [M.comparison_rows b y]
    exact rowSquare_le fun k => comparisonRow_bound hs ha k y
  have ax : (framePair F X B)^2 ≤ 6 * (M.comparisonSize b)^2 := by
    rw [t]
    have cs : (A j ⬝ᵥ v)^2 ≤ (A j ⬝ᵥ A j) * (v ⬝ᵥ v) := by
      simpa only [dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A j) v
    have nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    exact cs.trans ((mul_le_mul (M.normalizer_row_sq r hn d j) vv nn (by norm_num)).trans_eq (by ring))
  have corr : M.formEnergy F Z ≤ (K*gain (R^8))^2 := by
    have cv : AllFrames u := fun G => sol.convergence G
    apply le_trans _ (sol.frame_gain hr y)
    rw [←cv.formEnergy_sum r hf]
    exact Finset.single_le_sum (f:=fun i => M.formEnergy F (orbitLimit u F i))
      (fun i _ => formEnergy_nonneg r hf _) (Finset.mem_univ j)
  have cz : (framePair F X Z)^2 ≤ M.comparisonEnergy b y * (K*gain (R^8))^2 :=
    (formEnergy_cauchy r hf X Z).trans (mul_le_mul_of_nonneg_left corr (comparisonEnergy_nonneg r b y))
  change (framePair F X (B+Z))^2 ≤ _
  rw [framePair_swap,framePair_add,framePair_swap F B,framePair_swap F Z]
  linarith only [ax,cz,sq_nonneg (framePair F X B - framePair F X Z)]


theorem PointwiseSolution.comparison_integral_bound (sol : M.PointwiseSolution A (R^8) K q D H u)
    (hr : 0 < R) (r : M.Realizes p σ) (d : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (hs : (M.tip b).scale.S < modeShell) (ha : (M.tip b).scale.S^4 = (M.tip b).scale.a)
    (j : Fin 3) :
    Integrable (fun y => (M.comparisonProjection b A u j y)^2) flatMeasure ∧
      (∫ y, (M.comparisonProjection b A u j y)^2 ∂flatMeasure) ≤
        12 * (M.comparisonSize b)^2 + 2 * (K*gain (R^8))^2 * (12 * (M.comparisonSize b)^2 + 1/2) := by
  obtain ⟨i,bd⟩ := comparisonEnergy_mass r d hs ha
  have k := i.const_mul (2 * (K*gain (R^8))^2)
  have c := integrable_const (μ:=flatMeasure) (12 * (M.comparisonSize b)^2)
  have le := sol.comparison_sq hr r d hn hs ha j
  have m := (sol.comparison_measurable hs j).pow 2
  have g : Integrable (fun y => (M.comparisonProjection b A u j y)^2) flatMeasure :=
    (c.add k).mono' m (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact le y)
  refine ⟨g,(integral_mono g (c.add k) le).trans ?_⟩
  simp only [Pi.add_apply,integral_add c k,integral_const_mul]
  simpa using add_le_add_right (mul_le_mul_of_nonneg_left bd
    (by positivity : 0 ≤ 2 * (K*gain (R^8))^2)) (12 * (M.comparisonSize b)^2)


theorem comparison_projection_uniform {c : ℝ} (hc : 0 < c) (C K : ℝ) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 ≤ L ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {p v : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖v‖ ≤ c/4 →
      ∀ {M : IndependentMarking} {σ : Tip → Bool},
        M.Realizes (relativePeriod (R^8) p v) σ → M.densityClose →
        ∀ {A : Mat} {q D H : ℝ} {u : ℕ → SmoothPotentialTriple},
          M.PointwiseSolution A (R^8) K q D H u →
          A * intersection (relativePeriod (R^8) p v) * Aᵀ = 1 → ∀ b j,
          Integrable (fun y => (M.comparisonProjection b A u j y)^2) flatMeasure ∧
          (∫ y, (M.comparisonProjection b A u j y)^2 ∂flatMeasure) ≤ L * (R^8)^4 := by
  obtain ⟨ε,ep,cmp⟩ := comparison_uniform hc C
  let B := (shiftFactor c C)^2 * (collarCost / (2*Real.pi))
  let T := 12 * B^2
  have cp := collarCost_pos
  have tp : 0 ≤ T := by unfold T; positivity
  refine ⟨min ε 1,T + 2 * K^2 * (T+1/2),lt_min ep one_pos,by positivity,?_⟩
  intro R hr p v band hv M σ r d A q D H u sol hn b j
  have rp := hr.1
  have hs := (cmp R ⟨rp,hr.2.trans_le (min_le_left _ _)⟩ band hv r b).1
  obtain ⟨i,e⟩ := sol.comparison_integral_bound rp r d hn hs (r b).2.2.1 j
  refine ⟨i,e.trans ?_⟩
  have ap : 0 < R^8 := pow_pos rp _
  have al : R^8 ≤ 1 := pow_le_one₀ rp.le (hr.2.le.trans (min_le_right _ _))
  have sb : M.comparisonSize b ≤ B * (R^8)^2 := by
    unfold comparisonSize B
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (M.tip b).scale.ha.le (scale_strip hc rp band hv r b).1 2)
      (by positivity : 0 ≤ collarCost / (2*Real.pi))).trans_eq (by ring)
  have z : 12 * (M.comparisonSize b)^2 ≤ T * (R^8)^4 := by
    have sp : 0 ≤ M.comparisonSize b := by unfold comparisonSize; positivity
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp sb 2)
      (by norm_num : (0:ℝ) ≤ 12)).trans_eq (by unfold T; ring)
  have z' := z.trans (mul_le_of_le_one_right tp (pow_le_one₀ ap.le al))
  have g : gain (R^8) ≤ (R^8)^2 := by
    rw [gain,←Real.rpow_natCast (R^8) 2]
    exact Real.rpow_le_rpow_of_exponent_ge ap al (by norm_num)
  have kg : 2 * (K * gain (R^8))^2 ≤ 2 * K^2 * (R^8)^4 := by
    rw [mul_pow,←mul_assoc,show (R^8)^4 = ((R^8)^2)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg ap.le _) g 2) (by positivity)
  exact (add_le_add z (mul_le_mul kg (add_le_add_left z' _) (by positivity)
    (by positivity))).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
