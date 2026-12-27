import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitAxisDefect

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
local instance instCollarBoundTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Radial

theorem defect_bound_scalar {x p q u v B : ℝ} (xp : 0 < x) (px : x ≤ p) (qx : x ≤ q)
    (pq : p ≤ 2*q) (dif : |q^2-p^2| ≤ x^4) (bp : 0 ≤ B)
    (hu : |u-1| ≤ x^2*B) (hv : |v-1| ≤ x^2*B) :
    |u-v*(p^2/q^2)| ≤ p*q*(5*B+1) := by
  have qp := xp.trans_le qx
  have ratio : p^2/q^2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (xp.trans_le px).le pq 2]
  have diff : |1-p^2/q^2| ≤ x^2 := by
    rw [←div_self (by positivity : q^2 ≠ 0),←sub_div,abs_div,abs_of_pos (sq_pos_of_pos qp),
      div_le_iff₀ (sq_pos_of_pos qp)]
    exact dif.trans (by rw [show x^4 = x^2*x^2 by ring];gcongr)
  have term : |(v-1)*(p^2/q^2)| ≤ x^2*B*4 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ p^2/q^2)]
    exact mul_le_mul hv ratio (by positivity) (by positivity)
  calc
    _ = |(u-1)+(1-p^2/q^2) - (v-1)*(p^2/q^2)| := by ring_nf
    _ ≤ |u-1| + |1-p^2/q^2| + |(v-1)*(p^2/q^2)| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ x^2 * (5*B+1) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [sq];exact mul_le_mul px qx xp.le (xp.trans_le px).le)
      (by positivity)

theorem collarProfile_bound (x : C2) :
    |collarProfile modeShell x| ≤ cutoffDerivativeBound / (2*modeShell^2) := by
  have hp := modeShell_pos
  have bp := cutoffDerivativeBound_spec.1
  unfold collarProfile
  by_cases h : radiusSq x < modeShell
  · rw [deriv_cutoff_inner ((div_lt_one hp).mpr h),zero_div,abs_zero]
    positivity
  have le := le_of_not_gt h
  have xp := hp.trans_le le
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*modeShell*radiusSq x)]
  exact (div_le_div_of_nonneg_right (cutoffDerivativeBound_spec.2 _) (by positivity)).trans
    (div_le_div_of_nonneg_left bp (by positivity) (by rw [sq,←mul_assoc];gcongr))

theorem scaled_density_small {P : BackgroundScale} (ha : P.S^4 = P.a)
    {x S : ℝ} (hx : P.S ≤ x) (hs : P.S ≤ S) :
    |Radial.density P.a S x - 1| ≤ x^2*cutoffDerivativeBound := by
  have p := P.hS
  have xp := p.trans_le hx
  have sp := p.trans_le hs
  have bp := cutoffDerivativeBound_spec.1
  have one : P.S ≤ 1 := by have := P.fit;linarith only [this,core_sq_le]
  apply (density_error _ _ sp xp bp cutoffDerivativeBound_spec.2).trans
  rw [div_le_iff₀ (by positivity),←ha,←pow_mul]
  calc
    _ ≤ P.S^4 * cutoffDerivativeBound :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.le one (by decide)) bp
    _ = P.S^2 * cutoffDerivativeBound * (1 * P.S^2) := by ring
    _ ≤ _ := by gcongr;norm_num


def collarCost := 4 * (cutoffDerivativeBound / (2*modeShell^2)) + 5*cutoffDerivativeBound + 1

theorem collarCost_pos : 0 < collarCost := by
  unfold collarCost
  have := cutoffDerivativeBound_spec.1
  positivity

theorem axisDefect_bound {P : BackgroundScale} (ha : P.S^4 = P.a) (hs : P.S < modeShell)
    {x : C2} (hx : P.S ≤ radiusSq x) : |axisDefect P modeShell x| ≤ collarCost := by
  let r := radiusSq x
  let p := capQ P.a P.S x
  let q := capQ P.a modeShell x
  have sp := P.hS
  have rp : 0 < r := sp.trans_le hx
  have ap := P.ha
  have pp : 0 < p := capQ_pos ap sp x
  have qp : 0 < q := capQ_pos ap modeShell_pos x
  have one : P.S ≤ 1 := by have := P.fit;linarith only [this,core_sq_le]
  have ar : P.a ≤ r := ha ▸ (pow_le_of_le_one sp.le one (by decide : 4 ≠ 0)).trans hx
  have ep : p^2 = r^2 + P.a^4 * cutoff (r/P.S) := momentum_sq _ _ _
  have eq : q^2 = r^2 + P.a^4 * cutoff (r/modeShell) := momentum_sq _ _ _
  have px : r ≤ p := by nlinarith [mul_nonneg (by positivity : 0 ≤ P.a^4) (cutoff_nonneg (r/P.S))]
  have qx : r ≤ q := by nlinarith [mul_nonneg (by positivity : 0 ≤ P.a^4) (cutoff_nonneg (r/modeShell))]
  have pq : p ≤ 2*q := by
    have a2 : P.a^2 ≤ r := (pow_le_of_le_one (show 0 ≤ P.a from ap.le)
      (ha ▸ pow_le_one₀ sp.le one : P.a ≤ 1) (by decide)).trans ar
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ P.a^4) (cutoff_le_one (r/P.S)),
      pow_le_pow_left₀ (sq_nonneg _) a2 2]
  have dif : |q^2-p^2| ≤ r^4 := by
    rw [eq,ep,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ P.a^4)]
    apply (mul_le_of_le_one_right (by positivity) _).trans (pow_le_pow_left₀ ap.le ar 4)
    exact abs_le.mpr ⟨by linarith [cutoff_nonneg (r/modeShell),cutoff_le_one (r/P.S)],
      by linarith [cutoff_le_one (r/modeShell),cutoff_nonneg (r/P.S)]⟩
  have a := defect_bound_scalar rp px qx pq dif cutoffDerivativeBound_spec.1
    (scaled_density_small ha hx le_rfl) (scaled_density_small ha hx hs.le)
  have ratio : |p/q| ≤ 2 := by rw [abs_of_pos (by positivity),div_le_iff₀ qp];exact pq
  unfold axisDefect
  dsimp only
  apply (abs_add_le _ _).trans
  rw [collarCost,add_assoc]
  apply add_le_add
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (collarProfile_bound x) (by norm_num)) ratio
      (abs_nonneg _) (by have := cutoffDerivativeBound_spec.1;positivity)).trans_eq (by ring)
  · rw [abs_div,abs_mul,abs_of_nonneg (cutoff_nonneg _),abs_of_pos (mul_pos pp qp),
      div_le_iff₀ (mul_pos pp qp),mul_comm _ (p*q)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _)).trans a


open private comp_norm from Ricci5.KummerMarkedWedge

theorem comparison_marked_bound {M : IndependentMarking} {b : Tip}
    (hs : (M.tip b).scale.S < modeShell) (ha : (M.tip b).scale.S^4 = (M.tip b).scale.a)
    (s : Bool) (x : C2) (j : Fin 3) :
    |formPfCross (M.markedTest (component j) (.cap b s) x) (M.comparisonTest b (.cap b s) x)| ≤
      (M.tip b).scale.a^2 * collarCost / (4 * Real.pi) := by
  have cp := collarCost_pos
  by_cases small : radiusSq x < (M.tip b).scale.S
  · rw [comparison_inner hs s small,abs_zero]
    positivity
  let q := (M.tip b).rotation
  let e := star q * component j * q
  have eq : Quaternion.normSq e = 1 := by
    simp only [e,map_mul,Quaternion.normSq_star,comp_norm,show Quaternion.normSq q = 1 from
      (M.tip b).unit,one_mul]
  have le : |e.imI| ≤ 1 := by
    rw [Quaternion.normSq_def'] at eq
    nlinarith [sq_abs e.imI,sq_nonneg e.re,sq_nonneg e.imJ,sq_nonneg e.imK]
  rw [comparison_cross hs]
  rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity : 0 < 4*Real.pi)]
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_of_le_one_right (sq_nonneg _) le) (axisDefect_bound ha hs (le_of_not_gt small))
    (abs_nonneg _) (sq_nonneg _)) (by positivity)

def comparisonRow (M : IndependentMarking) (b : Tip) (j : Fin 3) :=
  M.collarAtlas.modePairing (M.collarAtlas.atFrame (M.markedTest (component j)))
    (M.collarAtlas.atFrame (M.comparisonTest b))

theorem comparisonRow_continuous {M : IndependentMarking} {b : Tip}
    (hs : (M.tip b).scale.S < modeShell) (j : Fin 3) : Continuous (M.comparisonRow b j) :=
  (M.collarAtlas.marked_regular (e:=component j) rfl).pair_continuous (comparison_probe hs).1

theorem comparisonRow_bound {M : IndependentMarking} {b : Tip}
    (hs : (M.tip b).scale.S < modeShell) (ha : (M.tip b).scale.S^4 = (M.tip b).scale.a)
    (j : Fin 3) (y : Resolved) :
    |M.comparisonRow b j y| ≤ (M.tip b).scale.a^2 * (collarCost / (2*Real.pi)) := by
  have cp := collarCost_pos
  suffices ∀ i : ChartIndex, ∀ x : C2,
      |formPfCross (M.markedTest (component j) i x) (M.comparisonTest b i x) /
        (2*Complex.normSq i.areaCoefficient)| ≤ (M.tip b).scale.a^2 * (collarCost / (2*Real.pi))
      from this _ _
  intro i x
  by_cases z : M.comparisonTest b i x = 0
  · rw [z,cross_zero_right,zero_div,abs_zero]
    positivity
  cases i with
  | window => exact (z rfl).elim
  | cap c s =>
    have e : c = b := by
      by_contra ne
      exact z (by simp [comparisonTest,fixedTest,ne])
    subst c
    have co : Complex.normSq (ChartIndex.cap b s).areaCoefficient = 1/4 := by
      cases s <;> norm_num [ChartIndex.areaCoefficient,Complex.normSq_apply]
    rw [co,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2*(1/4))]
    exact (div_le_div_of_nonneg_right (comparison_marked_bound hs ha s x j)
      (by norm_num : (0:ℝ) ≤ 2*(1/4))).trans_eq (by ring)

theorem comparisonRow_mass {M : IndependentMarking} {b : Tip}
    (hs : (M.tip b).scale.S < modeShell) (ha : (M.tip b).scale.S^4 = (M.tip b).scale.a)
    (j : Fin 3) :
    Integrable (fun y => (M.comparisonRow b j y)^2) flatMeasure ∧
      (∫ y, (M.comparisonRow b j y)^2 ∂flatMeasure) ≤
        (collarCost / (2*Real.pi))^2 * (M.tip b).scale.a^4 := by
  have i := ((comparisonRow_continuous hs j).pow 2).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  refine ⟨i,?_⟩
  have bd (y) : (M.comparisonRow b j y)^2 ≤ (collarCost / (2*Real.pi))^2 * (M.tip b).scale.a^4 := by
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (comparisonRow_bound hs ha j y) 2).trans_eq (by ring)
  simpa using integral_mono i (integrable_const _) bd


theorem comparison_mass_uniform {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ R ∈ Ioo (0:ℝ) ε, ∀ {p u : Labels},
      (∀ b, magnitude (p b) ∈ Icc c C) → ‖u‖ ≤ c/4 →
      ∀ {M : IndependentMarking} {σ : Tip → Bool},
        M.Realizes (relativePeriod (R^8) p u) σ → ∀ b j,
        Integrable (fun y => (M.comparisonRow b j y)^2) flatMeasure ∧
          (∫ y, (M.comparisonRow b j y)^2 ∂flatMeasure) ≤ K * (R^8)^4 := by
  obtain ⟨ε,ep,cmp⟩ := comparison_uniform hc C
  refine ⟨ε,(collarCost / (2*Real.pi))^2 * (shiftFactor c C)^4,ep,by positivity,?_⟩
  intro R hr p u band hu M σ real b j
  obtain ⟨i,bd⟩ := comparisonRow_mass (cmp R hr band hu real b).1 (real b).2.2.1 j
  refine ⟨i,bd.trans ?_⟩
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (M.tip b).scale.ha.le (scale_strip hc hr.1 band hu real b).1 4) (sq_nonneg _)

end Ricci5.Kummer.Forms.IndependentMarking
